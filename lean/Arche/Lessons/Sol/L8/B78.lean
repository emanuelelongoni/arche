import Mathlib
import Arche.Lessons.Catalogue.Sylow.OrderThirty
import Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsAndClasses

/-!
Solutions of exercises 7 to 14 on passing through a characteristic subgroup.
-/

namespace Arche.Lessons.Sol.L8.B78

open Subgroup
open scoped Pointwise

/-- `x.tech.pass-through-a-characteristic-subgroup.07.solution` -/
theorem frattini {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ)
    [Fact p.Prime] (P : Sylow p N) :
    (∀ g : G, (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom ≤ N) ∧
    (∀ g : G, ∃ n ∈ N, (P.toSubgroup.map N.subtype).map (MulAut.conj g).toMonoidHom
        = (P.toSubgroup.map N.subtype).map (MulAut.conj n).toMonoidHom ∧
      n⁻¹ * g ∈ normalizer (P.toSubgroup.map N.subtype : Set G)) ∧
    (∀ g : G, ∃ n ∈ N, ∃ h ∈ normalizer (P.toSubgroup.map N.subtype : Set G), g = n * h) ∧
    N ⊔ normalizer (P.toSubgroup.map N.subtype : Set G) = ⊤ := by
  have top : N ⊔ normalizer (P.toSubgroup.map N.subtype : Set G) = ⊤ := by
    rw [sup_comm]; exact P.normalizer_sup_eq_top
  set Q := P.toSubgroup.map N.subtype with hQ
  have le : ∀ g : G, Q.map (MulAut.conj g).toMonoidHom ≤ N := by
    rintro g x ⟨y, hy, rfl⟩
    have : y ∈ N := map_subtype_le _ hy
    exact ‹N.Normal›.conj_mem y this g
  have prod : ∀ g : G, ∃ n ∈ N, ∃ h ∈ normalizer (Q : Set G), g = n * h := by
    intro g
    have : g ∈ N ⊔ normalizer (Q : Set G) := by rw [top]; exact mem_top g
    have h2 : (g : G) ∈ (N : Set G) * (normalizer (Q : Set G) : Set G) := by
      rw [← normal_mul]; exact this
    obtain ⟨n, hn, h, hh, e⟩ := Set.mem_mul.mp h2
    exact ⟨n, hn, h, hh, e.symm⟩
  refine ⟨le, fun g => ?_, prod, top⟩
  obtain ⟨n, hn, h, hh, e⟩ := prod g
  have e' : n⁻¹ * g = h := by rw [e]; group
  refine ⟨n, hn, ?_, e' ▸ hh⟩
  have key : Q.map (MulAut.conj h).toMonoidHom = Q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_normalizer_iff.mp hh y).mp hy
    · intro hx
      refine ⟨h⁻¹ * x * h, ?_, ?_⟩
      · have := (mem_normalizer_iff.mp (inv_mem hh) x).mp hx
        simpa using this
      · simp [MulAut.conj_apply, mul_assoc]
  have comp : (MulAut.conj g).toMonoidHom =
      (MulAut.conj n).toMonoidHom.comp (MulAut.conj h).toMonoidHom := by
    ext x
    simp [e, MulAut.conj_apply, mul_assoc]
  rw [comp, ← map_map, key]

/-! ### Order thirty -/

open Arche.Lessons.Catalogue.Sylow in
/-- `x.tech.pass-through-a-characteristic-subgroup.08.solution` -/
theorem order_thirty :
    (∀ (G : Type*) [Group G], Nat.card G = 30 →
      (∀ P : Sylow 3 G, P.toSubgroup.Normal) ∧ (∀ Q : Sylow 5 G, Q.toSubgroup.Normal) ∧
      (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6) ∧
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 10) ∧
      (∀ (P : Sylow 3 G) (Q : Sylow 5 G), ∃ H : Subgroup G,
        (H : Set G) = (P : Set G) * (Q : Set G) ∧ Nat.card H = 15 ∧ H.index = 2 ∧ H.Normal ∧
        IsCyclic H ∧
        (∀ K : Subgroup H, Nat.card K = 5 → K = Q.toSubgroup.subgroupOf H) ∧
        (∀ K : Subgroup H, Nat.card K = 3 → K = P.toSubgroup.subgroupOf H) ∧
        (∀ f : MulAut H, (Q.toSubgroup.subgroupOf H).map f.toMonoidHom
            = Q.toSubgroup.subgroupOf H) ∧
        (∀ f : MulAut H, (P.toSubgroup.subgroupOf H).map f.toMonoidHom
            = P.toSubgroup.subgroupOf H) ∧
        (∀ x : G, Odd (orderOf x) → x ∈ H))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      (∀ P : Sylow p G, Nat.card P = p) →
        {g : G | orderOf g = p}.ncard = Nat.card (Sylow p G) * (p - 1)) ∧
    (∀ d : ℕ, d ∣ 6 ∧ d % 5 = 1 ↔ d = 1 ∨ d = 6) ∧
    (∃ (A : Subgroup (DihedralGroup 4)) (B : Subgroup A), A.Normal ∧ B.Normal ∧
      ¬ (B.map A.subtype).Normal) := by
  refine ⟨fun G _ hG => ?_, fun G _ _ p _ h =>
    Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared.elementsOfOrder h,
    fun d => ?_, ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨h3, h5, hH⟩ := OrderThirty.byCounting G hG
    have normal3 : ∀ P : Sylow 3 G, P.toSubgroup.Normal := fun P => by
      have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h3).1
      exact P.normal_of_subsingleton
    have normal5 : ∀ Q : Sylow 5 G, Q.toSubgroup.Normal := fun Q => by
      have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp h5).1
      exact Q.normal_of_subsingleton
    refine ⟨normal3, normal5, Or.inl h5, Or.inl h3, fun P Q => ?_⟩
    obtain ⟨H, hset, hcyc, hn, h15, h2, hodd⟩ := hH P Q
    have cP := OrderThirty.card3 hG P
    have cQ := OrderThirty.card5 hG Q
    have leP : P.toSubgroup ≤ H := fun x hx => by
      rw [← SetLike.mem_coe, hset]
      exact ⟨x, hx, 1, one_mem Q.toSubgroup, mul_one x⟩
    have leQ : Q.toSubgroup ≤ H := fun x hx => by
      rw [← SetLike.mem_coe, hset]
      exact ⟨1, one_mem P.toSubgroup, x, hx, one_mul x⟩
    have only : ∀ (S : Subgroup G), S ≤ H → ∀ K : Subgroup H, Nat.card K = Nat.card S →
        K = S.subgroupOf H := by
      intro S hS K hK
      rw [IsCyclic.subgroup_eq_iff_card_eq, hK,
        Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv]
    have aut : ∀ (S : Subgroup G), S ≤ H → ∀ f : MulAut H,
        (S.subgroupOf H).map f.toMonoidHom = S.subgroupOf H := by
      intro S hS f
      apply only S hS
      rw [← Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv]
      exact card_map_of_injective f.injective
    exact ⟨H, hset, h15, h2, hn, hcyc,
      fun K hK => only _ leQ K (hK.trans cQ.symm),
      fun K hK => only _ leP K (hK.trans cP.symm), aut _ leQ, aut _ leP, hodd⟩
  · constructor
    · rintro ⟨h, h'⟩
      have : d ≤ 6 := Nat.le_of_dvd (by norm_num) h
      interval_cases d <;> omega
    · rintro (rfl | rfl) <;> decide
  · let A : Subgroup (DihedralGroup 4) :=
      { carrier := {x | x = 1 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
              (b = 1 ∨ b = .r 2 ∨ b = .sr 0 ∨ b = .sr 2) →
              (a * b = 1 ∨ a * b = .r 2 ∨ a * b = .sr 0 ∨ a * b = .sr 2) := by decide
          exact fun {a b} => this a b
        inv_mem' := by
          have : ∀ a : DihedralGroup 4, (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
              (a⁻¹ = 1 ∨ a⁻¹ = .r 2 ∨ a⁻¹ = .sr 0 ∨ a⁻¹ = .sr 2) := by decide
          exact fun {a} => this a }
    have memA : ∀ x, x ∈ A ↔ x = 1 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2 := fun _ => Iff.rfl
    let s : A := ⟨.sr 0, by rw [memA]; decide⟩
    let B : Subgroup A := zpowers s
    have memB : ∀ x : A, x ∈ B ↔ x.1 = 1 ∨ x.1 = .sr 0 := by
      intro x
      constructor
      · rintro ⟨k, rfl⟩
        have s2 : s ^ (2 : ℤ) = 1 := by
          apply Subtype.ext
          show (DihedralGroup.sr 0 : DihedralGroup 4) ^ (2 : ℤ) = 1
          decide
        rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
        · left
          show ((s ^ (2 * m) : A) : DihedralGroup 4) = 1
          rw [zpow_mul, s2, one_zpow]; rfl
        · right
          show ((s ^ (2 * m + 1) : A) : DihedralGroup 4) = .sr 0
          rw [zpow_add, zpow_mul, s2, one_zpow, one_mul, zpow_one]
      · rintro (h | h)
        · have : x = 1 := Subtype.ext h
          rw [this]; exact one_mem _
        · have : x = s := Subtype.ext h
          rw [this]; exact mem_zpowers s
    refine ⟨A, B, ⟨fun a ha g => ?_⟩, ⟨fun b hb g => ?_⟩, fun h => ?_⟩
    · have : ∀ a g : DihedralGroup 4, (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
          (g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = .r 2 ∨ g * a * g⁻¹ = .sr 0 ∨
            g * a * g⁻¹ = .sr 2) := by decide
      exact this a g ha
    · have : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
          (b = 1 ∨ b = .sr 0) → (a * b * a⁻¹ = 1 ∨ a * b * a⁻¹ = .sr 0) := by decide
      rw [memB] at hb ⊢
      exact this g.1 b.1 g.2 hb
    · have m : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ B.map A.subtype :=
        ⟨s, mem_zpowers s, rfl⟩
      obtain ⟨y, hy, e⟩ := h.conj_mem _ m (.r 1)
      rcases (memB y).mp hy with c | c
      · rw [show A.subtype y = y.1 from rfl, c] at e
        revert e; decide
      · rw [show A.subtype y = y.1 from rfl, c] at e
        revert e; decide

/-! ### A normal subgroup isomorphic to `D₄` -/

/-- A subgroup of order four and exponent two that lies in `{1, z, reflections}` contains two
different reflections. -/
private lemma has_reflection {n : ℕ} [NeZero n] (K : Subgroup (DihedralGroup n))
    (z : DihedralGroup n) (hK : Nat.card K = 4)
    (inv : ∀ x ∈ K, x = 1 ∨ x = z ∨ ∃ a, x = .sr a) : ∃ a, DihedralGroup.sr a ∈ K := by
  by_contra h
  push Not at h
  have sub : (K : Set (DihedralGroup n)) ⊆ {1, z} := by
    intro x hx
    rcases inv x hx with rfl | rfl | ⟨a, rfl⟩
    · simp
    · simp
    · exact absurd hx (h a)
  have le := Set.ncard_le_ncard sub (Set.toFinite _)
  have two : ({1, z} : Set (DihedralGroup n)).ncard ≤ 2 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    simp
  have : (K : Set (DihedralGroup n)).ncard = 4 := hK
  omega

/-- `x.tech.pass-through-a-characteristic-subgroup.09.solution` -/
theorem d4_normal :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], (N ≃* DihedralGroup 4) →
      ∃ K : Subgroup G, K ≤ N ∧ K.Normal ∧ IsCyclic K ∧ Nat.card K = 4 ∧
        (K.subgroupOf N).Characteristic ∧
        ∀ L : Subgroup N, IsCyclic L → Nat.card L = 4 → L = K.subgroupOf N) ∧
    (∃ N : Subgroup (DihedralGroup 8), N.Normal ∧ Nat.card N = 8 ∧ N.index = 2 ∧
      (∀ x, x ∈ N ↔ ∃ k : ZMod 8, x = .r (2 * k) ∨ x = .sr (2 * k)) ∧
      Nonempty (DihedralGroup 4 ≃* N) ∧
      (∀ K : Subgroup (DihedralGroup 8), K.Normal → ¬ Nonempty (K ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ∧
      (∀ a b : ZMod 8, (DihedralGroup.sr a * .sr b = .sr b * .sr a ↔ a - b = 0 ∨ a - b = 4) ∧
        (DihedralGroup.sr a * .sr b = .sr b * .sr a →
          DihedralGroup.sr a * .sr b = 1 ∨ DihedralGroup.sr a * .sr b = .r 4)) ∧
      (∀ K : Subgroup (DihedralGroup 8), Nat.card K = 4 → (∀ x ∈ K, x * x = 1) →
        ∃ a : ZMod 8, ∀ x, x ∈ K ↔ x = 1 ∨ x = .r 4 ∨ x = .sr a ∨ x = .sr (a + 4)) ∧
      (∃ V W : Subgroup N, V ≠ W ∧
        (∀ x : N, x ∈ V ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr 0 ∨ x.1 = .sr 4) ∧
        (∀ x : N, x ∈ W ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr 2 ∨ x.1 = .sr 6) ∧
        ¬ V.Characteristic ∧ ¬ W.Characteristic ∧
        (∀ L : Subgroup N, Nat.card L = 4 → (∀ x ∈ L, x * x = 1) → L = V ∨ L = W) ∧
        ∃ c : MulAut N, (∀ x : N, (c x).1 = .r 1 * x.1 * (DihedralGroup.r 1)⁻¹) ∧
          V.map c.toMonoidHom = W ∧ W.map c.toMonoidHom = V ∧ ∀ n : N, c ≠ MulAut.conj n)) := by
  constructor
  · intro G _ N _ e
    set g : N := e.symm (.r 1) with hg
    have o : orderOf g = 4 := by
      rw [hg, MulEquiv.orderOf_eq]
      exact DihedralGroup.orderOf_r_one
    have four : ∀ y : DihedralGroup 4, orderOf y = 4 → y ∈ zpowers (DihedralGroup.r 1 : DihedralGroup 4) := by
      intro y hy
      cases y with
      | r i =>
        refine ⟨(i.val : ℤ), ?_⟩
        show (DihedralGroup.r 1 : DihedralGroup 4) ^ ((i.val : ℕ) : ℤ) = .r i
        rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      | sr i => rw [DihedralGroup.orderOf_sr] at hy; omega
    have memg : ∀ y : N, orderOf y = 4 → y ∈ zpowers g := by
      intro y hy
      have := four (e y) (by rw [MulEquiv.orderOf_eq]; exact hy)
      obtain ⟨k, hk⟩ := this
      refine ⟨k, e.injective ?_⟩
      show e (g ^ k) = e y
      rw [map_zpow, hg, e.apply_symm_apply]
      exact hk
    have only : ∀ L : Subgroup N, IsCyclic L → Nat.card L = 4 → L = zpowers g := by
      intro L hL h4
      have : Finite N := Finite.of_equiv _ e.symm.toEquiv
      obtain ⟨x, hx⟩ := L.isCyclic_iff_exists_zpowers_eq.mp hL
      have ox : orderOf x = 4 := by rw [← Nat.card_zpowers, hx, h4]
      have le : L ≤ zpowers g := by rw [← hx, zpowers_le]; exact memg x ox
      exact eq_of_le_of_card_ge le (by rw [Nat.card_zpowers, o, h4])
    have ch : (zpowers g).Characteristic := by
      rw [characteristic_iff_map_eq]
      intro f
      apply only
      · exact isCyclic_of_surjective _ (f.subgroupMap (zpowers g)).surjective
      · rw [card_map_of_injective (show Function.Injective f.toMonoidHom from f.injective), Nat.card_zpowers, o]
    have back : ((zpowers g).map N.subtype).subgroupOf N = zpowers g :=
      comap_map_eq_self_of_injective N.subtype_injective _
    refine ⟨(zpowers g).map N.subtype, map_subtype_le _, inferInstance, ?_, ?_, ?_, ?_⟩
    · exact isCyclic_of_surjective _ ((zpowers g).equivMapOfInjective N.subtype
        N.subtype_injective).surjective
    · rw [card_map_of_injective N.subtype_injective, Nat.card_zpowers, o]
    · rw [back]; exact ch
    · rw [back]; exact only
  · let f : DihedralGroup 4 →* DihedralGroup 8 :=
      MonoidHom.mk' (fun x => match x with
        | .r i => .r (2 * (i.val : ZMod 8))
        | .sr i => .sr (2 * (i.val : ZMod 8))) (by decide)
    have inj : Function.Injective f := by
      have : ∀ a b : DihedralGroup 4, f a = f b → a = b := by decide
      exact fun a b => this a b
    set N := f.range with hN
    have mem : ∀ x, x ∈ N ↔ ∃ k : ZMod 8, x = .r (2 * k) ∨ x = .sr (2 * k) := by
      have h1 : ∀ x : DihedralGroup 8, (∃ y, f y = x) ↔
          ∃ k : ZMod 8, x = .r (2 * k) ∨ x = .sr (2 * k) := by decide
      exact h1
    have card : Nat.card N = 8 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, DihedralGroup.nat_card]
    have ix : N.index = 2 := by
      have := card_mul_index N
      rw [card, DihedralGroup.nat_card] at this
      omega
    have nN : N.Normal := normal_of_index_eq_two ix
    have comm : ∀ a b : ZMod 8, (DihedralGroup.sr a * .sr b = .sr b * .sr a ↔ a - b = 0 ∨ a - b = 4) ∧
        (DihedralGroup.sr a * .sr b = .sr b * .sr a →
          DihedralGroup.sr a * .sr b = 1 ∨ DihedralGroup.sr a * .sr b = .r 4) := by decide
    have shape : ∀ K : Subgroup (DihedralGroup 8), Nat.card K = 4 → (∀ x ∈ K, x * x = 1) →
        ∃ a : ZMod 8, ∀ x, x ∈ K ↔ x = 1 ∨ x = .r 4 ∨ x = .sr a ∨ x = .sr (a + 4) := by
      intro K hK sq
      have invs : ∀ x : DihedralGroup 8, x * x = 1 → x = 1 ∨ x = .r 4 ∨ ∃ a, x = .sr a := by
        decide
      obtain ⟨a, ha⟩ := has_reflection K (.r 4) hK (fun x hx => invs x (sq x hx))
      refine ⟨a, ?_⟩
      have sub : (K : Set (DihedralGroup 8)) ⊆ {1, .r 4, .sr a, .sr (a + 4)} := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        have key : ∀ (a : ZMod 8) (x : DihedralGroup 8), x * x = 1 →
            (.sr a * x) * (.sr a * x) = 1 →
            x = 1 ∨ x = .r 4 ∨ x = .sr a ∨ x = .sr (a + 4) := by decide
        exact key a x (sq x hx) (sq _ (mul_mem ha hx))
      have big : ({1, .r 4, .sr a, .sr (a + 4)} : Set (DihedralGroup 8)).ncard ≤ 4 := by
        refine (Set.ncard_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
        simp
      have eq := Set.eq_of_subset_of_ncard_le sub (big.trans (le_of_eq hK.symm)) (Set.toFinite _)
      intro x
      rw [← SetLike.mem_coe, eq]
      simp
    have noV : ∀ K : Subgroup (DihedralGroup 8), K.Normal → ¬ Nonempty (K ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
      rintro K hn ⟨e⟩
      have hK : Nat.card K = 4 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; rfl
      have sq : ∀ x ∈ K, x * x = 1 := by
        intro x hx
        have h2 : ∀ v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), v * v = 1 := by decide
        have : (⟨x, hx⟩ : K) * ⟨x, hx⟩ = 1 :=
          e.injective (by rw [map_mul, map_one]; exact h2 _)
        exact congrArg Subtype.val this
      obtain ⟨a, ha⟩ := shape K hK sq
      have m : DihedralGroup.sr a ∈ K := (ha _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have c := (ha _).mp (hn.conj_mem _ m (.r 1))
      have no : ∀ a : ZMod 8,
          ¬ (DihedralGroup.r 1 * .sr a * (DihedralGroup.r 1)⁻¹ = 1 ∨
            DihedralGroup.r 1 * .sr a * (DihedralGroup.r 1)⁻¹ = .r 4 ∨
            DihedralGroup.r 1 * .sr a * (DihedralGroup.r 1)⁻¹ = .sr a ∨
            DihedralGroup.r 1 * .sr a * (DihedralGroup.r 1)⁻¹ = .sr (a + 4)) := by decide
      exact no a c
    refine ⟨N, nN, card, ix, mem, ⟨MonoidHom.ofInjective inj⟩, noV, comm, shape, ?_⟩
    have four : ∀ (a : ZMod 8), (a = 0 ∨ a = 2) → ∃ V : Subgroup N,
        ∀ x : N, x ∈ V ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr a ∨ x.1 = .sr (a + 4) := by
      intro a ha
      have cl : ∀ (a : ZMod 8) (x y : DihedralGroup 8),
          (x = 1 ∨ x = .r 4 ∨ x = .sr a ∨ x = .sr (a + 4)) →
          (y = 1 ∨ y = .r 4 ∨ y = .sr a ∨ y = .sr (a + 4)) →
          (x * y⁻¹ = 1 ∨ x * y⁻¹ = .r 4 ∨ x * y⁻¹ = .sr a ∨ x * y⁻¹ = .sr (a + 4)) := by decide
      refine ⟨Subgroup.ofDiv
        {x : N | x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr a ∨ x.1 = .sr (a + 4)}
        ⟨1, Or.inl rfl⟩ (fun x hx y hy => cl a x.1 y.1 hx hy), fun x => Iff.rfl⟩
    obtain ⟨V, hV⟩ := four 0 (Or.inl rfl)
    obtain ⟨W, hW⟩ := four 2 (Or.inr rfl)
    have hV' : ∀ x : N, x ∈ V ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr 0 ∨ x.1 = .sr 4 := by
      intro x; rw [hV]; rfl
    have hW' : ∀ x : N, x ∈ W ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr 2 ∨ x.1 = .sr 6 := by
      intro x; rw [hW]; rfl
    let c : MulAut N := MulAut.conjNormal (H := N) (.r 1)
    have hc : ∀ x : N, (c x).1 = .r 1 * x.1 * (DihedralGroup.r 1)⁻¹ :=
      fun x => MulAut.conjNormal_apply _ _
    have inV : (⟨.sr 0, (mem _).mpr ⟨0, Or.inr (by decide)⟩⟩ : N) ∈ V :=
      (hV' _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have swap : ∀ (S T : Subgroup N), (∀ x ∈ S, c x ∈ T) → Nat.card S = Nat.card T →
        S.map c.toMonoidHom = T := by
      intro S T h hc'
      refine eq_of_le_of_card_ge ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact h x hx
      · rw [card_map_of_injective (show Function.Injective c.toMonoidHom from c.injective), hc']
    have cardS : ∀ (S : Subgroup N) (a : ZMod 8), (a = 0 ∨ a = 2) →
        (∀ x : N, x ∈ S ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr a ∨ x.1 = .sr (a + 4)) →
        Nat.card S = 4 := by
      intro S a ha hS
      have img : (N.subtype '' (S : Set N)) = {1, .r 4, .sr a, .sr (a + 4)} := by
        ext x
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact (hS y).mp hy
        · intro h
          have hx : x ∈ N := by
            rcases h with rfl | rfl | rfl | rfl
            · exact one_mem _
            · exact (mem _).mpr ⟨2, Or.inl (by decide)⟩
            · exact (mem _).mpr (by rcases ha with rfl | rfl <;> decide)
            · exact (mem _).mpr (by rcases ha with rfl | rfl <;> decide)
          exact ⟨⟨x, hx⟩, (hS _).mpr h, rfl⟩
      have h4 : (N.subtype '' (S : Set N)).ncard = 4 := by
        rw [img]
        rcases ha with rfl | rfl <;>
          rw [Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
            Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
            Set.ncard_pair (by decide)]
      rw [Set.ncard_image_of_injective _ N.subtype_injective] at h4
      exact h4
    have cV := cardS V 0 (Or.inl rfl) hV
    have cW := cardS W 2 (Or.inr rfl) hW
    have k1 : ∀ x : DihedralGroup 8, (x = 1 ∨ x = .r 4 ∨ x = .sr 0 ∨ x = .sr 4) →
        (.r 1 * x * (DihedralGroup.r 1)⁻¹ = 1 ∨ .r 1 * x * (DihedralGroup.r 1)⁻¹ = .r 4 ∨
          .r 1 * x * (DihedralGroup.r 1)⁻¹ = .sr 2 ∨
          .r 1 * x * (DihedralGroup.r 1)⁻¹ = .sr 6) := by decide
    have k2 : ∀ x : DihedralGroup 8, (x = 1 ∨ x = .r 4 ∨ x = .sr 2 ∨ x = .sr 6) →
        (.r 1 * x * (DihedralGroup.r 1)⁻¹ = 1 ∨ .r 1 * x * (DihedralGroup.r 1)⁻¹ = .r 4 ∨
          .r 1 * x * (DihedralGroup.r 1)⁻¹ = .sr 0 ∨
          .r 1 * x * (DihedralGroup.r 1)⁻¹ = .sr 4) := by decide
    have vw : V.map c.toMonoidHom = W := swap V W (fun x hx => by
      rw [hW', hc]; exact k1 _ ((hV' x).mp hx)) (cV.trans cW.symm)
    have wv : W.map c.toMonoidHom = V := swap W V (fun x hx => by
      rw [hV', hc]; exact k2 _ ((hW' x).mp hx)) (cW.trans cV.symm)
    have ne : V ≠ W := by
      intro h
      rw [h, hW'] at inV
      change (DihedralGroup.sr 0 : DihedralGroup 8) = 1 ∨ (.sr 0 : DihedralGroup 8) = .r 4 ∨
        (.sr 0 : DihedralGroup 8) = .sr 2 ∨ (.sr 0 : DihedralGroup 8) = .sr 6 at inV
      revert inV; decide
    have two : ∀ L : Subgroup N, Nat.card L = 4 → (∀ x ∈ L, x * x = 1) → L = V ∨ L = W := by
      intro L hL sq
      have hL' : Nat.card (L.map N.subtype) = 4 := by
        rw [card_map_of_injective N.subtype_injective, hL]
      obtain ⟨a, ha⟩ := shape (L.map N.subtype) hL' (by
        rintro _ ⟨x, hx, rfl⟩
        rw [← map_mul, sq x hx, map_one])
      have aN : DihedralGroup.sr a ∈ N := by
        obtain ⟨y, _, e⟩ := (ha (.sr a)).mpr (Or.inr (Or.inr (Or.inl rfl)))
        exact e ▸ y.2
      have even : ∀ a : ZMod 8, (∃ k : ZMod 8, (DihedralGroup.sr a : DihedralGroup 8) = .r (2 * k)
          ∨ DihedralGroup.sr a = .sr (2 * k)) → a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by decide
      have mL : ∀ x : N, x ∈ L ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr a ∨ x.1 = .sr (a + 4) := by
        intro x
        rw [← ha]
        exact (mem_map_iff_mem N.subtype_injective).symm
      have same : ∀ (S : Subgroup N) (b : ZMod 8),
          (∀ x : N, x ∈ S ↔ x.1 = 1 ∨ x.1 = .r 4 ∨ x.1 = .sr b ∨ x.1 = .sr (b + 4)) →
          (a = b ∨ a = b + 4) → L = S := by
        intro S b hS hab
        have swap4 : ∀ (b : ZMod 8) (y : DihedralGroup 8),
            (y = 1 ∨ y = .r 4 ∨ y = .sr (b + 4) ∨ y = .sr (b + 4 + 4)) ↔
            (y = 1 ∨ y = .r 4 ∨ y = .sr b ∨ y = .sr (b + 4)) := by decide
        ext x
        rw [mL, hS]
        rcases hab with rfl | rfl
        · rfl
        · exact swap4 b x.1
      rcases even a ((mem _).mp aN) with h | h | h | h
      · exact Or.inl (same V 0 hV (Or.inl h))
      · exact Or.inr (same W 2 hW (Or.inl h))
      · exact Or.inl (same V 0 hV (Or.inr (by rw [h]; decide)))
      · exact Or.inr (same W 2 hW (Or.inr (by rw [h]; decide)))
    refine ⟨V, W, ne, hV', hW', ?_, ?_, two, c, hc, vw, wv, ?_⟩
    · intro h
      exact ne ((characteristic_iff_map_eq.mp h c).symm.trans vw)
    · intro h
      exact ne (wv.symm.trans (characteristic_iff_map_eq.mp h c))
    · intro n h
      have : ∀ m : DihedralGroup 8, (∃ k : ZMod 8, m = .r (2 * k) ∨ m = .sr (2 * k)) →
          ¬ (.r 1 * .sr 0 * (DihedralGroup.r 1)⁻¹ = m * .sr 0 * m⁻¹ ∧
            (.r 1 * .r 2 * (DihedralGroup.r 1)⁻¹ : DihedralGroup 8) = m * .r 2 * m⁻¹) := by decide
      refine this n.1 ((mem _).mp n.2) ⟨?_, ?_⟩
      · have e1 := congrArg Subtype.val (DFunLike.congr_fun h
          ⟨.sr 0, (mem _).mpr ⟨0, Or.inr (by decide)⟩⟩)
        rw [hc] at e1
        exact e1
      · have e2 := congrArg Subtype.val (DFunLike.congr_fun h
          ⟨.r 2, (mem _).mpr ⟨1, Or.inl (by decide)⟩⟩)
        rw [hc] at e2
        exact e2

/-! ### A normal subgroup isomorphic to `S₃` -/

/-- `x.tech.pass-through-a-characteristic-subgroup.10.solution` -/
theorem s3_direct_factor {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (e : N ≃* Equiv.Perm (Fin 3)) :
    (centralizer (N : Set G)).Normal ∧ N ⊓ centralizer (N : Set G) = ⊥ ∧
    N ⊔ centralizer (N : Set G) = ⊤ ∧
    (∀ g : G, ∃ n ∈ N, ∃ c ∈ centralizer (N : Set G), g = n * c) ∧
    ∃ m : N × centralizer (N : Set G) ≃* G, ∀ p, m p = p.1.1 * p.2.1 := by
  have cn : (centralizer (N : Set G)).Normal := inferInstance
  have centre : ∀ z : Equiv.Perm (Fin 3), (∀ y, y * z = z * y) → z = 1 := by decide
  have meet : N ⊓ centralizer (N : Set G) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hc⟩
    have h : e ⟨x, hx⟩ = 1 := by
      refine centre _ (fun y => ?_)
      have comm : (e.symm y) * ⟨x, hx⟩ = ⟨x, hx⟩ * e.symm y :=
        Subtype.ext (mem_centralizer_iff.mp hc _ (e.symm y).2)
      have := congrArg e comm
      rwa [map_mul, map_mul, e.apply_symm_apply] at this
    rw [MulEquiv.map_eq_one_iff] at h
    exact mem_bot.mpr (congrArg Subtype.val h)
  have prod : ∀ g : G, ∃ n ∈ N, ∃ c ∈ centralizer (N : Set G), g = n * c := by
    intro g
    open Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsAndClasses in
    obtain ⟨σ, hσ⟩ := aut_S₃_by_transpositions.1
      ((e.symm.trans (MulAut.conjNormal (H := N) g)).trans e)
    set n : N := e.symm σ with hn
    refine ⟨n, n.2, (n : G)⁻¹ * g, ?_, by group⟩
    rw [mem_centralizer_iff]
    intro x hx
    have h := DFunLike.congr_fun hσ (e ⟨x, hx⟩)
    have h' : MulAut.conjNormal (H := N) g ⟨x, hx⟩ = n * ⟨x, hx⟩ * n⁻¹ := by
      apply e.injective
      simp only [MulEquiv.trans_apply, e.symm_apply_apply, MulAut.conj_apply] at h
      rw [h, map_mul, map_mul, map_inv, hn, e.apply_symm_apply]
    have h'' : g * x * g⁻¹ = n * x * (n : G)⁻¹ := by
      have := congrArg Subtype.val h'
      rwa [MulAut.conjNormal_apply] at this
    have hgx : g * x = n * x * (n : G)⁻¹ * g := by rw [← h'']; group
    calc x * ((n : G)⁻¹ * g) = (n : G)⁻¹ * (n * x * (n : G)⁻¹ * g) := by group
      _ = (n : G)⁻¹ * g * x := by rw [← hgx]; group
  have join : N ⊔ centralizer (N : Set G) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨n, hn, c, hc, rfl⟩ := prod g
    exact mul_mem (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hc)
  refine ⟨cn, meet, join, prod, ?_⟩
  have commute : ∀ (a : N) (b : centralizer (N : Set G)), Commute (a : G) (b : G) :=
    fun a b => mem_centralizer_iff.mp b.2 a a.2
  let m : N × centralizer (N : Set G) →* G :=
    MonoidHom.noncommCoprod N.subtype (centralizer (N : Set G)).subtype commute
  have bij : Function.Bijective m := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ h
      change (a : G) * b = 1 at h
      have ha : (a : G) ∈ N ⊓ centralizer (N : Set G) :=
        ⟨a.2, by rw [eq_inv_of_mul_eq_one_left h]; exact (centralizer (N : Set G)).inv_mem b.2⟩
      rw [meet, mem_bot] at ha
      rw [ha, one_mul] at h
      exact Prod.ext (Subtype.ext ha) (Subtype.ext h)
    · intro g
      obtain ⟨n, hn, c, hc, h⟩ := prod g
      exact ⟨(⟨n, hn⟩, ⟨c, hc⟩), h.symm⟩
  exact ⟨MulEquiv.ofBijective m bij, fun p => rfl⟩

/-! ### A minimal normal subgroup of a minimal normal subgroup -/

/-- Minimal normal subgroup. -/
def MinNormal {G : Type*} [Group G] (M : Subgroup G) : Prop :=
  M ≠ ⊥ ∧ M.Normal ∧ ∀ K : Subgroup G, K.Normal → K ≤ M → K = ⊥ ∨ K = M

/-- A characteristic subgroup of a minimal normal subgroup is trivial or everything. -/
private lemma char_of_minimal {G : Type*} [Group G] {M : Subgroup G} (hM : MinNormal M)
    (C : Subgroup M) [C.Characteristic] : C = ⊥ ∨ C = ⊤ := by
  have := hM.2.1
  rcases hM.2.2 (C.map M.subtype) inferInstance (map_subtype_le _) with h | h
  · exact Or.inl ((map_eq_bot_iff_of_injective _ M.subtype_injective).mp h)
  · refine Or.inr (map_injective M.subtype_injective ?_)
    rw [h, ← MonoidHom.range_eq_map, range_subtype]

private abbrev A4 := alternatingGroup (Fin 4)

set_option maxRecDepth 100000 in
/-- The normal subgroups of `A₄`. -/
private lemma a4_normals :
    ∃ V : Subgroup A4, (∀ x, x ∈ V ↔ x * x = 1) ∧
      ∀ H : Subgroup A4, H.Normal → H = ⊥ ∨ H = V ∨ H = ⊤ := by
  have closed : ∀ a b : A4, a * a = 1 → b * b = 1 → (a * b⁻¹) * (a * b⁻¹) = 1 := by decide
  let V : Subgroup A4 := Subgroup.ofDiv {x : A4 | x * x = 1} ⟨1, by simp⟩
    (fun a ha b hb => closed a b ha hb)
  have memV : ∀ x, x ∈ V ↔ x * x = 1 := fun x => Iff.rfl
  refine ⟨V, memV, fun H hH => ?_⟩
  have cV : Nat.card V = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight memV), Nat.card_eq_fintype_card]; decide
  have c12 : Nat.card A4 = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  by_cases h3 : ∃ x ∈ H, x * x ≠ 1
  · right; right
    obtain ⟨x, hx, hx2⟩ := h3
    have nine : ∀ x : A4, x * x ≠ 1 →
        (insert 1 (Finset.univ.image (fun g : A4 => g * x * g⁻¹) ∪
          Finset.univ.image (fun g : A4 => g * (x * x) * g⁻¹))).card = 9 := by decide
    have sub : ((insert 1 (Finset.univ.image (fun g : A4 => g * x * g⁻¹) ∪
          Finset.univ.image (fun g : A4 => g * (x * x) * g⁻¹)) : Finset A4) : Set A4) ⊆ H := by
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_insert_iff, Set.mem_union, Set.mem_range] at hy
      rcases hy with rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩
      · exact one_mem H
      · exact hH.conj_mem _ hx g
      · exact hH.conj_mem _ (mul_mem hx hx) g
    have le := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset, nine x hx2] at le
    have le' : 9 ≤ Nat.card H := le
    have d := card_subgroup_dvd_card H
    rw [c12] at d
    have : Nat.card H = 12 := by
      have := Nat.le_of_dvd (by norm_num) d
      interval_cases h : Nat.card H <;> omega
    exact eq_top_of_card_eq H (this.trans c12.symm)
  · push Not at h3
    have le : H ≤ V := fun x hx => h3 x hx
    by_cases hb : H = ⊥
    · exact Or.inl hb
    right; left
    obtain ⟨x, hx, x1⟩ := H.bot_or_exists_ne_one.resolve_left hb
    have all : ∀ x : A4, x * x = 1 → x ≠ 1 → ∀ y : A4, y * y = 1 → y ≠ 1 →
        ∃ g : A4, y = g * x * g⁻¹ := by decide
    refine le_antisymm le (fun y hy => ?_)
    by_cases y1 : y = 1
    · rw [y1]; exact one_mem H
    obtain ⟨g, rfl⟩ := all x (h3 x hx) x1 y hy y1
    exact hH.conj_mem _ hx g

private lemma general (G : Type*) [Group G] (M : Subgroup G) (hM : MinNormal M) :
    (∀ C : Subgroup M, C.Characteristic → C = ⊥ ∨ C = ⊤) ∧
    (∀ L : Subgroup M, MinNormal L → L ≠ ⊤ → ¬ (L.map M.subtype).Normal) ∧
    (MinNormal (⊤ : Subgroup M) ↔ IsSimpleGroup M) ∧
    (Finite G → ((∀ L : Subgroup M, MinNormal L → MinNormal (L.map M.subtype)) ↔
      IsSimpleGroup M)) := by
  have nt : Nontrivial M := (nontrivial_iff_ne_bot M).mpr hM.1
  have notnormal : ∀ L : Subgroup M, MinNormal L → L ≠ ⊤ → ¬ (L.map M.subtype).Normal := by
    intro L hL ne h
    rcases hM.2.2 _ h (map_subtype_le _) with h0 | h1
    · exact hL.1 ((map_eq_bot_iff_of_injective _ M.subtype_injective).mp h0)
    · refine ne (map_injective M.subtype_injective ?_)
      rw [h1, ← MonoidHom.range_eq_map, range_subtype]
  have simple : MinNormal (⊤ : Subgroup M) ↔ IsSimpleGroup M := by
    constructor
    · intro h
      exact { eq_bot_or_eq_top_of_normal := fun K hK => h.2.2 K hK le_top }
    · intro h
      exact ⟨top_ne_bot, inferInstance, fun K hK _ => IsSimpleGroup.eq_bot_or_eq_top_of_normal K⟩
  refine ⟨fun C _ => char_of_minimal hM C, notnormal, simple, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let S : Set (Subgroup M) := {K | K.Normal ∧ K ≠ ⊥}
    obtain ⟨L, ⟨⟨Ln, Lb⟩, Lmin⟩⟩ := (Set.toFinite S).exists_minimal
      ⟨⊤, inferInstance, top_ne_bot⟩
    have mL : MinNormal L := by
      refine ⟨Lb, Ln, fun K hK le => ?_⟩
      by_cases hb : K = ⊥
      · exact Or.inl hb
      · exact Or.inr (le_antisymm le (Lmin ⟨hK, hb⟩ le))
    by_cases top : L = ⊤
    · exact simple.mp (top ▸ mL)
    · exact absurd (h L mL).2.1 (notnormal L mL top)
  · intro L hL
    have : L = ⊤ := (have := hL.2.1; h.eq_bot_or_eq_top_of_normal L).resolve_left hL.1
    subst this
    rwa [← MonoidHom.range_eq_map, range_subtype]

set_option maxRecDepth 100000 in
/-- `x.tech.pass-through-a-characteristic-subgroup.11.solution` -/
theorem minimal_normal_not_transitive :
    (¬ ∀ (G : Type) [Group G] [Finite G] (M : Subgroup G) (L : Subgroup M),
        MinNormal M → MinNormal L → MinNormal (L.map M.subtype)) ∧
    (∃ (V : Subgroup (alternatingGroup (Fin 4))) (L : Subgroup V),
      (∀ x, x ∈ V ↔ x * x = 1) ∧ Nat.card V = 4 ∧ (∀ a b : V, a * b = b * a) ∧
      MinNormal V ∧ MinNormal L ∧ Nat.card L = 2 ∧
      (∀ x : V, x ∈ L ↔ x = 1 ∨ x.1.1 = Equiv.swap 0 1 * Equiv.swap 2 3) ∧
      ¬ (L.map V.subtype).Normal ∧ ¬ MinNormal (L.map V.subtype) ∧ ¬ IsSimpleGroup V ∧
      (∀ H : Subgroup (alternatingGroup (Fin 4)), H.Normal → H = ⊥ ∨ H = V ∨ H = ⊤)) ∧
    (∀ x : alternatingGroup (Fin 4),
      (Finset.univ.image (fun g => g * x * g⁻¹)).card =
        if x = 1 then 1 else if x * x = 1 then 3 else 4) ∧
    (Finset.univ.filter (fun x : alternatingGroup (Fin 4) => x * x = 1 ∧ x ≠ 1)).card = 3 ∧
    (∃ x y : alternatingGroup (Fin 4), x * x ≠ 1 ∧ y * y ≠ 1 ∧ ¬ IsConj x y) ∧
    (∀ (G : Type*) [Group G] (M : Subgroup G), MinNormal M →
      (∀ C : Subgroup M, C.Characteristic → C = ⊥ ∨ C = ⊤) ∧
      (∀ L : Subgroup M, MinNormal L → L ≠ ⊤ → ¬ (L.map M.subtype).Normal) ∧
      (MinNormal (⊤ : Subgroup M) ↔ IsSimpleGroup M) ∧
      (Finite G → ((∀ L : Subgroup M, MinNormal L → MinNormal (L.map M.subtype)) ↔
        IsSimpleGroup M))) := by
  obtain ⟨V, memV, normals⟩ := a4_normals
  have cV : Nat.card V = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight memV), Nat.card_eq_fintype_card]; decide
  have c12 : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have vn : V.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have : ∀ x g : A4, x * x = 1 → (g * x * g⁻¹) * (g * x * g⁻¹) = 1 := by decide
    exact (memV _).mpr (this x g ((memV x).mp hx))
  have vb : V ≠ ⊥ := by
    intro h; rw [h, card_bot] at cV; omega
  have mV : MinNormal V := by
    refine ⟨vb, vn, fun K hK le => ?_⟩
    rcases normals K hK with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at le
      have : V = ⊤ := top_le_iff.mp le
      rw [this, card_top, c12] at cV; omega
  have abV : ∀ a b : V, a * b = b * a := by
    have : ∀ a b : A4, a * a = 1 → b * b = 1 → a * b = b * a := by decide
    exact fun a b => Subtype.ext (this a.1 b.1 ((memV _).mp a.2) ((memV _).mp b.2))
  let t : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have tv : t ∈ V := (memV t).mpr (by decide)
  let s : V := ⟨t, tv⟩
  let L : Subgroup V := zpowers s
  have os : orderOf s = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext
      show t ^ 2 = 1
      decide
    · intro h
      have : t = 1 := congrArg Subtype.val h
      revert this; decide
  have cL : Nat.card L = 2 := by rw [Nat.card_zpowers, os]
  have mL : MinNormal L := by
    refine ⟨fun h => by rw [h, card_bot] at cL; omega,
      ⟨fun x hx g => by rw [abV g x, mul_inv_cancel_right]; exact hx⟩, fun K _ le => ?_⟩
    have d := card_dvd_of_le le
    rw [cL] at d
    rcases (Nat.dvd_prime Nat.prime_two).mp d with h | h
    · exact Or.inl (card_eq_one.mp h)
    · exact Or.inr (eq_of_le_of_card_ge le (by omega))
  have memL : ∀ x : V, x ∈ L ↔ x = 1 ∨ x.1.1 = Equiv.swap 0 1 * Equiv.swap 2 3 := by
    intro x
    have s2 : s ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((orderOf s : ℕ) : ℤ) by rw [os]; rfl, zpow_natCast, pow_orderOf_eq_one]
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left
        show s ^ (2 * m) = 1
        rw [zpow_mul, s2, one_zpow]
      · right
        show (s ^ (2 * m + 1)).1.1 = _
        rw [zpow_add, zpow_mul, s2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | h)
      · exact one_mem L
      · have : x = s := Subtype.ext (Subtype.ext h)
        rw [this]; exact mem_zpowers s
  have notn : ¬ (L.map V.subtype).Normal := by
    refine (general A4 V mV).2.1 L mL (fun h => ?_)
    rw [h, card_top, cV] at cL; omega
  have notsimple : ¬ IsSimpleGroup V := by
    intro h
    have := mL.2.1
    rcases h.eq_bot_or_eq_top_of_normal L with h1 | h1
    · exact mL.1 h1
    · rw [h1, card_top, cV] at cL; omega
  refine ⟨fun h => notn (h A4 V L mV mL).2.1,
    ⟨V, L, memV, cV, abV, mV, mL, cL, memL, notn, fun h => notn h.2.1, notsimple, normals⟩,
    by decide, by decide, ?_, general⟩
  have : ∃ x y : A4, x * x ≠ 1 ∧ y * y ≠ 1 ∧ ∀ g : A4, g * x * g⁻¹ ≠ y := by decide
  obtain ⟨x, y, hx, hy, h⟩ := this
  refine ⟨x, y, hx, hy, fun c => ?_⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp c
  exact h g hg

/-! ### The missing step -/

/-- `x.tech.pass-through-a-characteristic-subgroup.12.solution` -/
theorem missing_step {G : Type*} [Group G] (M : Subgroup G) (hM : MinNormal M) :
    (commutator M).Characteristic ∧ (center M).Characteristic ∧
    ((commutator M).map M.subtype).Normal ∧ ((center M).map M.subtype).Normal ∧
    (commutator M = ⊥ ∨ commutator M = ⊤) ∧ (center M = ⊥ ∨ center M = ⊤) ∧
    ((∀ a b : M, a * b = b * a) ∨ (commutator M = ⊤ ∧ center M = ⊥)) := by
  have := hM.2.1
  have d := char_of_minimal hM (commutator M)
  have z := char_of_minimal hM (center M)
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, d, z, ?_⟩
  by_cases ab : ∀ a b : M, a * b = b * a
  · exact Or.inl ab
  refine Or.inr ⟨d.resolve_left (fun h => ab (fun a b => ?_)),
    z.resolve_right (fun h => ab (fun a b => ?_))⟩
  · have := commutator_mem_commutator (H₁ := (⊤ : Subgroup M)) (H₂ := ⊤) (mem_top a) (mem_top b)
    rw [← commutator_def] at this
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  · have : b ∈ center M := h ▸ mem_top b
    exact mem_center_iff.mp this a

/-! ### Sign of a translation -/

/-- A permutation all of whose points have period exactly `p` has only `p`-cycles. -/
private lemma cycleType_regular {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (p m : ℕ) (hp : 1 < p) (hcard : Fintype.card α = p * m) (hpow : σ ^ p = 1)
    (free : ∀ x, ∀ k, 0 < k → k < p → (σ ^ k) x ≠ x) :
    σ.cycleType = Multiset.replicate m p := by
  have all : ∀ n ∈ σ.cycleType, n = p := by
    intro n hn
    rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    have hc' : c ∈ σ.cycleFactorsFinset := hc
    obtain ⟨cyc, ag⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc'
    show c.supportFinset.card = p
    rw [← cyc.orderOf]
    have powers : ∀ k, ∀ x ∈ c.supportFinset, (c ^ k) x = (σ ^ k) x ∧ (c ^ k) x ∈ c.supportFinset := by
      intro k x hx
      induction k with
      | zero => exact ⟨rfl, hx⟩
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih.1]
        exact ⟨ag _ ih.2, Equiv.Perm.apply_mem_supportFinset.mpr ih.2⟩
    have one : c ^ p = 1 := by
      ext x
      by_cases hx : x ∈ c.supportFinset
      · rw [(powers p x hx).1, hpow]
      · rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (Equiv.Perm.notMem_supportFinset_iff.mp hx)]
        rfl
    have le : orderOf c ≤ p := orderOf_le_of_pow_eq_one (by omega) one
    have pos : 0 < orderOf c := orderOf_pos c
    rcases le.lt_or_eq with lt | eq
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp
        (fun h => cyc.ne_one (Equiv.Perm.supportFinset_eq_empty_iff.mp h))
      have h := (powers (orderOf c) x hx).1
      rw [pow_orderOf_eq_one] at h
      exact absurd h.symm (free x _ pos lt)
    · exact eq
  have supp : σ.supportFinset = Finset.univ := by
    ext x
    have := free x 1 one_pos hp
    rw [pow_one] at this
    simpa [Equiv.Perm.supportFinset] using this
  have rep := Multiset.eq_replicate_card.mpr all
  have s := σ.sum_cycleType
  rw [supp, Finset.card_univ, hcard, rep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at s
  have : σ.cycleType.card = m := Nat.eq_of_mul_eq_mul_left (by omega) s
  rw [rep, this]

/-- Left translation by an element of order `p` in a group of order `p * m`. -/
private lemma translation_cycleType {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G)
    (p m : ℕ) (hp : 1 < p) (hg : orderOf g = p) (hG : Nat.card G = p * m) :
    (MulAction.toPermHom G G g).cycleType = Multiset.replicate m p := by
  refine cycleType_regular _ p m hp (by rw [← Nat.card_eq_fintype_card, hG]) ?_ ?_
  · rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  · intro x k k0 kp h
    rw [← map_pow] at h
    change g ^ k * x = x at h
    exact pow_ne_one_of_lt_orderOf (by omega) (hg ▸ kp) (mul_eq_right.mp h)

private lemma index_two_of_odd_translation {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (t : G) (ht : Equiv.Perm.sign (MulAction.toPermHom G G t) = -1) :
    Function.Surjective (Equiv.Perm.sign.comp (MulAction.toPermHom G G)) ∧
      (Equiv.Perm.sign.comp (MulAction.toPermHom G G)).ker.index = 2 := by
  have onto : Function.Surjective (Equiv.Perm.sign.comp (MulAction.toPermHom G G)) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨t, ht⟩
  refine ⟨onto, ?_⟩
  rw [index_ker, MonoidHom.range_eq_top.mpr onto, card_top]; simp

/-- `x.tech.pass-through-a-characteristic-subgroup.13.solution` -/
theorem twice_odd (G : Type*) [Group G] (m : ℕ) (hm : Odd m) (hG : Nat.card G = 2 * m) :
    (∃ t : G, orderOf t = 2) ∧
    ∀ [Fintype G] [DecidableEq G],
      (∀ t : G, orderOf t = 2 →
        (∀ x : G, t * x ≠ x) ∧ (MulAction.toPermHom G G t) ^ 2 = 1 ∧
        (MulAction.toPermHom G G t).cycleType = Multiset.replicate m 2 ∧
        Equiv.Perm.sign (MulAction.toPermHom G G t) = -1) ∧
      Function.Surjective (Equiv.Perm.sign.comp (MulAction.toPermHom G G)) ∧
      (Equiv.Perm.sign.comp (MulAction.toPermHom G G)).ker.Normal ∧
      (Equiv.Perm.sign.comp (MulAction.toPermHom G G)).ker.index = 2 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by have := hm.pos; omega)
  have ex : ∃ t : G, orderOf t = 2 :=
    exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; exact dvd_mul_right 2 m)
  refine ⟨ex, ?_⟩
  intro _ _
  have each : ∀ t : G, orderOf t = 2 →
      (∀ x : G, t * x ≠ x) ∧ (MulAction.toPermHom G G t) ^ 2 = 1 ∧
      (MulAction.toPermHom G G t).cycleType = Multiset.replicate m 2 ∧
      Equiv.Perm.sign (MulAction.toPermHom G G t) = -1 := by
    intro t ht
    have ct := translation_cycleType t 2 m (by omega) ht hG
    refine ⟨fun x h => ?_, by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one], ct, ?_⟩
    · rw [mul_eq_right.mp h, orderOf_one] at ht; omega
    · rw [Equiv.Perm.sign_of_cycleType, ct, Multiset.sum_replicate, Multiset.card_replicate,
        smul_eq_mul]
      exact Odd.neg_one_pow (by obtain ⟨k, hk⟩ := hm; exact ⟨3 * k + 1, by omega⟩)
  obtain ⟨t, ht⟩ := ex
  have h := index_two_of_odd_translation t (each t ht).2.2.2
  exact ⟨each, h.1, inferInstance, h.2⟩

/-- `x.tech.pass-through-a-characteristic-subgroup.14.solution` -/
theorem four_times_odd (G : Type*) [Group G] (m : ℕ) (hm : Odd m) (hG : Nat.card G = 4 * m)
    (g : G) (hg : orderOf g = 4) :
    (∀ x : G, Nat.card (MulAction.orbit (zpowers g) x) = 4 ∧
      MulAction.orbit (zpowers g) x = (zpowers g : Set G) * {x}) ∧
    (∀ [Fintype G] [DecidableEq G],
      (MulAction.toPermHom G G g).cycleType = Multiset.replicate m 4 ∧
      (∀ c : Equiv.Perm G, c.IsCycle → c.supportFinset.card = 4 → Equiv.Perm.sign c = -1) ∧
      Equiv.Perm.sign (MulAction.toPermHom G G g) = -1 ∧
      (∀ y : G, Odd (orderOf y) → Equiv.Perm.sign (MulAction.toPermHom G G y) = 1)) ∧
    ∃ (H : Subgroup G) (K : Subgroup H), H.Normal ∧ H.index = 2 ∧ Nat.card H = 2 * m ∧
      K.Normal ∧ K.index = 2 ∧ Nat.card K = m ∧ (∀ x : H, x ∈ K ↔ x ^ m = 1) ∧
      K.Characteristic ∧ (K.map H.subtype).Normal ∧ (K.map H.subtype).Characteristic ∧
      Nat.card (K.map H.subtype) = m ∧
      (∀ y : G, y ∈ K.map H.subtype ↔ Odd (orderOf y)) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by have := hm.pos; omega)
  have orbit : ∀ x : G, Nat.card (MulAction.orbit (zpowers g) x) = 4 ∧
      MulAction.orbit (zpowers g) x = (zpowers g : Set G) * {x} := by
    intro x
    have e : MulAction.orbit (zpowers g) x = (fun h => h * x) '' (zpowers g : Set G) := by
      ext y
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h.1, h.2, rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩
    refine ⟨?_, by rw [e, Set.mul_singleton]⟩
    rw [e, Nat.card_image_of_injective (mul_left_injective x), ← hg, ← Nat.card_zpowers]
    rfl
  have signs : ∀ [Fintype G] [DecidableEq G],
      (MulAction.toPermHom G G g).cycleType = Multiset.replicate m 4 ∧
      (∀ c : Equiv.Perm G, c.IsCycle → c.supportFinset.card = 4 → Equiv.Perm.sign c = -1) ∧
      Equiv.Perm.sign (MulAction.toPermHom G G g) = -1 ∧
      (∀ y : G, Odd (orderOf y) → Equiv.Perm.sign (MulAction.toPermHom G G y) = 1) := by
    intro _ _
    have oddEven : ∀ y : G, Odd (orderOf y) →
        Equiv.Perm.sign (MulAction.toPermHom G G y) = 1 := by
      rintro y ⟨j, hj⟩
      have ysq : y = (y ^ (j + 1)) ^ 2 := by
        rw [← pow_mul, show (j + 1) * 2 = orderOf y + 1 by omega, pow_succ, pow_orderOf_eq_one,
          one_mul]
      conv_lhs => rw [ysq]
      rw [map_pow, map_pow, Int.units_sq]
    have ct := translation_cycleType g 4 m (by omega) hg hG
    refine ⟨ct, fun c cyc h4 => by rw [cyc.sign, h4]; decide, ?_, oddEven⟩
    rw [Equiv.Perm.sign_of_cycleType, ct, Multiset.sum_replicate, Multiset.card_replicate,
      smul_eq_mul]
    exact Odd.neg_one_pow (by obtain ⟨k, hk⟩ := hm; exact ⟨5 * k + 2, by omega⟩)
  refine ⟨orbit, signs, ?_⟩
  let := Fintype.ofFinite G
  have odd : Equiv.Perm.sign (MulAction.toPermHom G G g) = -1 := signs.2.2.1
  set s := Equiv.Perm.sign.comp (MulAction.toPermHom G G) with hs
  have two : s.ker.index = 2 := (index_two_of_odd_translation g odd).2
  set H := s.ker with hH
  have nH : H.Normal := inferInstance
  have cH : Nat.card H = 2 * m := by
    have := card_mul_index H
    rw [two, hG] at this
    omega
  obtain ⟨-, rest⟩ := twice_odd H m hm cH
  have exK : ∃ K : Subgroup H, K.Normal ∧ K.index = 2 := by
    obtain ⟨-, -, nK, iK⟩ := @rest (Fintype.ofFinite H) (Classical.decEq H)
    exact ⟨_, nK, iK⟩
  obtain ⟨K, nK, iK⟩ := exK
  have cK : Nat.card K = m := by
    have := card_mul_index K
    rw [iK, cH] at this
    omega
  have inK : ∀ x : H, x ∈ K → x ^ m = 1 := by
    intro x hx
    have : (⟨x, hx⟩ : K) ^ Nat.card K = 1 := pow_card_eq_one'
    rw [cK] at this
    exact congrArg Subtype.val this
  have desc : ∀ x : H, x ∈ K ↔ x ^ m = 1 := by
    refine fun x => ⟨inK x, fun h => ?_⟩
    have sq : x ^ 2 ∈ K := sq_mem_of_index_two iK x
    obtain ⟨k, hk⟩ := hm
    have : x = ((x ^ 2) ^ k)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_mul, ← pow_succ', ← hk]
      exact h
    rw [this]
    exact inv_mem (pow_mem sq k)
  have chK : K.Characteristic := by
    rw [characteristic_iff_le_comap]
    intro f x hx
    rw [mem_comap, desc]
    show (f x) ^ m = 1
    rw [← map_pow, (desc x).mp hx, map_one]
  have nKG : (K.map H.subtype).Normal := inferInstance
  have cardK : Nat.card (K.map H.subtype) = m := by
    rw [card_map_of_injective H.subtype_injective, cK]
  have oddset : ∀ y : G, y ∈ K.map H.subtype ↔ Odd (orderOf y) := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Subgroup.coe_subtype, Subgroup.orderOf_coe]
      exact hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one (inK x hx))
    · rintro ⟨j, hj⟩
      have ysq : y = (y ^ 2) ^ (j + 1) := by
        rw [← pow_mul, show 2 * (j + 1) = orderOf y + 1 by omega, pow_succ, pow_orderOf_eq_one,
          one_mul]
      have yH : y ∈ H := by
        rw [ysq]
        exact pow_mem (sq_mem_of_index_two two y) _
      refine ⟨⟨y, yH⟩, (desc _).mpr ?_, rfl⟩
      have o : orderOf (⟨y, yH⟩ : H) = orderOf y := Subgroup.orderOf_mk y yH
      have d : orderOf y ∣ 2 * m := by
        rw [← o, ← cH]; exact orderOf_dvd_natCard _
      have : orderOf y ∣ m :=
        (Nat.Coprime.dvd_of_dvd_mul_left
          (Nat.coprime_two_right.mpr ⟨j, hj⟩) d)
      exact orderOf_dvd_iff_pow_eq_one.mp (o ▸ this)
  have chG : (K.map H.subtype).Characteristic := by
    rw [characteristic_iff_le_comap]
    intro f y hy
    rw [mem_comap, oddset]
    show Odd (orderOf (f y))
    rw [MulEquiv.orderOf_eq]
    exact (oddset y).mp hy
  exact ⟨H, K, nH, two, cH, nK, iK, cK, desc, chK, nKG, chG, cardK, oddset⟩

end Arche.Lessons.Sol.L8.B78
