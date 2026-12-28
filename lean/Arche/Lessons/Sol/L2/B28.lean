import Mathlib
import Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification

/-!
Certificates for the solutions of exercises 13 to 16 on posets and 1 to 4 on sets, families and
multisets.
-/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L2.B28

universe u v

/-! ### Sets, images and preimages -/

/-- x.grp.order.sets-families-multisets.01.solution -/
theorem sets_one (t : ZMod 12 → ZMod 12) (ht : ∀ x, t x = 3 * x) :
    (List.ofFn (fun i : Fin 12 => t (i.val : ZMod 12))
      = [0, 3, 6, 9, 0, 3, 6, 9, 0, 3, 6, 9]) ∧
    Set.range t = {0, 3, 6, 9} ∧ t ⁻¹' {0} = {0, 4, 8} ∧ t ⁻¹' {3} = {1, 5, 9} ∧
    ({1, 5, 9} : Set (ZMod 12)) = (fun x => 1 + x) '' {0, 4, 8} ∧ t ⁻¹' {1} = ∅ ∧
    t '' {0, 2, 4, 6, 8, 10} = {0, 6} ∧
    t ⁻¹' {0, 6} = {0, 4, 8} ∪ {2, 6, 10} ∧ t ⁻¹' {0, 6} = {0, 2, 4, 6, 8, 10} ∧
    Equiv.Perm.sign '' (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = {1} ∧
    Equiv.Perm.sign ⁻¹' ({-1} : Set ℤˣ)
      = ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3))) ∧
    Equiv.Perm.sign '' ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) = {1, -1} := by
  have e : t = fun x => 3 * x := funext ht
  subst e
  have img : ∀ (A B : Finset (ZMod 12)), A.image (fun x => 3 * x) = B →
      (fun x : ZMod 12 => 3 * x) '' (A : Set (ZMod 12)) = B := by
    rintro A B rfl; rw [Finset.coe_image]
  have pre : ∀ (A B : Finset (ZMod 12)), Finset.univ.filter (fun x => 3 * x ∈ A) = B →
      (fun x : ZMod 12 => 3 * x) ⁻¹' (A : Set (ZMod 12)) = B := by
    rintro A B rfl; ext x; simp
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := img Finset.univ {0, 3, 6, 9} (by decide)
    simpa [Set.image_univ] using this
  · simpa using pre {0} {0, 4, 8} (by decide)
  · simpa using pre {3} {1, 5, 9} (by decide)
  · have : ({0, 4, 8} : Finset (ZMod 12)).image (fun x => 1 + x) = {1, 5, 9} := by decide
    have h := congrArg (fun s : Finset (ZMod 12) => (s : Set (ZMod 12))) this
    simpa only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] using h.symm
  · simpa using pre {1} ∅ (by decide)
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using
      img {0, 2, 4, 6, 8, 10} {0, 6} (by decide)
  · have := pre {0, 6} ({0, 4, 8} ∪ {2, 6, 10}) (by decide)
    simpa only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton] using this
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using
      pre {0, 6} {0, 2, 4, 6, 8, 10} (by decide)
  · apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨1, one_mem _, map_one _⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact Equiv.Perm.mem_alternatingGroup.mp hg
  · ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    revert g; decide
  · rw [Set.image_pair, map_one, Equiv.Perm.sign_swap (by decide)]

/-- x.grp.order.sets-families-multisets.02.solution -/
theorem sets_two (s : ZMod 12 → ZMod 12) (hs : ∀ x, s x = x ^ 2) :
    s ⁻¹' {0} = {0, 6} ∧ s ⁻¹' {1} = {1, 5, 7, 11} ∧ s ⁻¹' {4} = {2, 4, 8, 10} ∧
    s ⁻¹' {9} = {3, 9} ∧
    s ⁻¹' (s '' {2}) = {2, 4, 8, 10} ∧
    s ⁻¹' (s '' {1, 2, 3}) = ({0, 6} : Set (ZMod 12))ᶜ ∧
    s ⁻¹' {0, 1, 2, 3} = {0, 1, 5, 6, 7, 11} ∧
    s '' (s ⁻¹' {0, 1, 2, 3}) = {0, 1} ∧
    ({0, 1, 2, 3} : Set (ZMod 12)) ∩ Set.range s = {0, 1} ∧
    ({2} : Set (ZMod 12)) ⊂ s ⁻¹' (s '' {2}) ∧
    ({1, 2, 3} : Set (ZMod 12)) ⊂ s ⁻¹' (s '' {1, 2, 3}) ∧
    s '' (s ⁻¹' {0, 1, 2, 3}) ⊂ {0, 1, 2, 3} ∧
    ¬ Function.Injective s ∧ ¬ Function.Surjective s := by
  have e : s = fun x => x ^ 2 := funext hs
  subst e
  have pre : ∀ (A B : Finset (ZMod 12)), Finset.univ.filter (fun x => x ^ 2 ∈ A) = B →
      (fun x : ZMod 12 => x ^ 2) ⁻¹' (A : Set (ZMod 12)) = B := by
    rintro A B rfl; ext x; simp
  have img : ∀ (A B : Finset (ZMod 12)), A.image (fun x => x ^ 2) = B →
      (fun x : ZMod 12 => x ^ 2) '' (A : Set (ZMod 12)) = B := by
    rintro A B rfl; rw [Finset.coe_image]
  have i2 : (fun x : ZMod 12 => x ^ 2) '' {2} = {4} := by
    simpa using img {2} {4} (by decide)
  have i3 : (fun x : ZMod 12 => x ^ 2) '' {1, 2, 3} = {1, 4, 9} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using img {1, 2, 3} {1, 4, 9} (by decide)
  have p4 : (fun x : ZMod 12 => x ^ 2) ⁻¹' {4} = {2, 4, 8, 10} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using pre {4} {2, 4, 8, 10} (by decide)
  have p149 : (fun x : ZMod 12 => x ^ 2) ⁻¹' {1, 4, 9} = ({0, 6} : Set (ZMod 12))ᶜ := by
    have := pre {1, 4, 9} (Finset.univ \ {0, 6}) (by decide)
    simpa only [Finset.coe_sdiff, Finset.coe_univ, ← Set.compl_eq_univ_sdiff, Finset.coe_insert,
      Finset.coe_singleton] using this
  have pB : (fun x : ZMod 12 => x ^ 2) ⁻¹' {0, 1, 2, 3} = {0, 1, 5, 6, 7, 11} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      pre {0, 1, 2, 3} {0, 1, 5, 6, 7, 11} (by decide)
  have iB : (fun x : ZMod 12 => x ^ 2) '' {0, 1, 5, 6, 7, 11} = {0, 1} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      img {0, 1, 5, 6, 7, 11} {0, 1} (by decide)
  have proper : ∀ A B : Finset (ZMod 12), A ⊂ B → (A : Set (ZMod 12)) ⊂ (B : Set (ZMod 12)) :=
    fun A B h => Finset.coe_ssubset.mpr h
  refine ⟨?_, ?_, p4, ?_, ?_, ?_, pB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using pre {0} {0, 6} (by decide)
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using pre {1} {1, 5, 7, 11} (by decide)
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using pre {9} {3, 9} (by decide)
  · rw [i2, p4]
  · rw [i3, p149]
  · rw [pB, iB]
  · rw [← Set.image_preimage_eq_inter_range, pB, iB]
  · rw [i2, p4]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      proper {2} {2, 4, 8, 10} (by decide)
  · rw [i3, p149]
    have := proper {1, 2, 3} (Finset.univ \ {0, 6}) (by decide)
    simpa only [Finset.coe_sdiff, Finset.coe_univ, ← Set.compl_eq_univ_sdiff, Finset.coe_insert,
      Finset.coe_singleton] using this
  · rw [pB, iB]
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      proper {0, 1} {0, 1, 2, 3} (by decide)
  · intro h
    have : (1 : ZMod 12) = 5 := h (by decide)
    exact absurd this (by decide)
  · intro h
    obtain ⟨x, hx⟩ := h 2
    revert x; decide

/-- x.grp.order.sets-families-multisets.03.solution -/
theorem sets_three :
    (∀ (X : Type u) (Y : Type v) (f : X → Y) (B : Set Y),
      (∀ x : X, (x ∈ f ⁻¹' Bᶜ ↔ f x ∈ Bᶜ) ∧ (f x ∈ Bᶜ ↔ f x ∉ B) ∧
        (f x ∉ B ↔ x ∉ f ⁻¹' B) ∧ (x ∉ f ⁻¹' B ↔ x ∈ (f ⁻¹' B)ᶜ)) ∧
      f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ) ∧
    -- a relation that is not total, with preimage `{x | ∃ y ∈ B, R x y}`
    (∃ (R : Unit → Unit → Prop) (B : Set Unit), (∀ x y z, R x y → R x z → y = z) ∧
      (¬ ∀ x, ∃ y, R x y) ∧ {x | ∃ y ∈ Bᶜ, R x y} ≠ {x | ∃ y ∈ B, R x y}ᶜ) ∧
    -- a relation that is not single-valued
    (∃ (R : Unit → Bool → Prop) (B : Set Bool), (∀ x, ∃ y, R x y) ∧
      (¬ ∀ x y z, R x y → R x z → y = z) ∧
      {x | ∃ y ∈ Bᶜ, R x y} ≠ {x | ∃ y ∈ B, R x y}ᶜ) := by
  refine ⟨fun X Y f B => ⟨fun x => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩, rfl⟩, ?_, ?_⟩
  · refine ⟨fun _ _ => False, ∅, fun _ _ _ h => h.elim, fun h => (h ()).elim (fun _ h => h), ?_⟩
    intro h
    have := (Set.ext_iff.mp h ()).mpr (by simp)
    simp at this
  · refine ⟨fun _ _ => True, {true}, fun _ => ⟨true, trivial⟩,
      fun h => Bool.noConfusion (h () true false trivial trivial), ?_⟩
    intro h
    have := (Set.ext_iff.mp h ()).mp ⟨false, by simp, trivial⟩
    exact this ⟨true, rfl, trivial⟩

/-- x.grp.order.sets-families-multisets.04.solution -/
theorem sets_four (X : Type u) (Y : Type v) (f : X → Y) :
    (∀ A : Set X, A ⊆ f ⁻¹' (f '' A)) ∧
    ((∀ A : Set X, f ⁻¹' (f '' A) = A) ↔ Function.Injective f) ∧
    (∀ B : Set Y, f '' (f ⁻¹' B) = B ∩ Set.range f) ∧
    ((∀ B : Set Y, f '' (f ⁻¹' B) = B) ↔ Function.Surjective f) ∧
    ((∀ A : Set X, f '' Aᶜ = (f '' A)ᶜ) ↔ Function.Bijective f) := by
  refine ⟨fun A => Set.subset_preimage_image f A, ?_, fun B => Set.image_preimage_eq_inter_range,
    ?_, ?_⟩
  · constructor
    · intro h x x' e
      have : x' ∈ f ⁻¹' (f '' {x}) := ⟨x, rfl, e⟩
      rw [h] at this
      exact this.symm
    · exact fun h A => h.preimage_image A
  · constructor
    · intro h y
      have : y ∈ f '' (f ⁻¹' {y}) := by rw [h]; rfl
      obtain ⟨x, _, e⟩ := this
      exact ⟨x, e⟩
    · exact fun h B => h.image_preimage B
  · constructor
    · intro h
      refine ⟨fun x x' e => ?_, fun y => ?_⟩
      · by_contra hne
        have : f x' ∈ f '' ({x}ᶜ : Set X) := ⟨x', fun c => hne (c.symm), rfl⟩
        rw [h] at this
        exact this ⟨x, rfl, e⟩
      · have : y ∈ f '' (∅ : Set X)ᶜ := by rw [h]; simp
        obtain ⟨x, _, e⟩ := this
        exact ⟨x, e⟩
    · exact fun h A => Set.image_compl_eq h

/-! ### A least non-trivial subgroup -/

/-- `G` has a least non-trivial subgroup. -/
def HasLeast (G : Type*) [Group G] : Prop := ∃ L : Subgroup G, L ≠ ⊥ ∧ ∀ H : Subgroup G, H ≠ ⊥ → L ≤ H

theorem ne_bot_of_prime_card {G : Type*} [Group G] (H : Subgroup G) (h : (Nat.card H).Prime) :
    H ≠ ⊥ := by
  rintro rfl
  rw [Subgroup.card_bot] at h
  exact Nat.not_prime_one h

theorem ne_bot_of_mem {G : Type*} [Group G] {H : Subgroup G} {x : G} (hx : x ∈ H) (h : x ≠ 1) :
    H ≠ ⊥ := fun c => h (by rwa [c, Subgroup.mem_bot] at hx)

theorem eq_of_le_prime {G : Type*} [Group G] {L H : Subgroup G} (hL : L ≠ ⊥) (le : L ≤ H)
    (h : (Nat.card H).Prime) : L = H := by
  have : Finite H := Nat.finite_of_card_ne_zero h.ne_zero
  have d : Nat.card L ∣ Nat.card H := Subgroup.card_dvd_of_le le
  rcases (Nat.dvd_prime h).mp d with c | c
  · exact absurd (Subgroup.card_eq_one.mp c) hL
  · exact Subgroup.eq_of_le_of_card_ge le c.ge

theorem no_least_of_two {G : Type*} [Group G] (H K : Subgroup G) (hH : (Nat.card H).Prime)
    (hK : (Nat.card K).Prime) (ne : H ≠ K) : ¬ HasLeast G := by
  rintro ⟨L, hL, h⟩
  exact ne ((eq_of_le_prime hL (h H (ne_bot_of_prime_card H hH)) hH).symm.trans
    (eq_of_le_prime hL (h K (ne_bot_of_prime_card K hK)) hK))

theorem least_of_unique {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (hG : IsPGroup p G)
    (L : Subgroup G) (hL : Nat.card L = p) (u : ∀ M : Subgroup G, Nat.card M = p → M = L) :
    L ≠ ⊥ ∧ ∀ H : Subgroup G, H ≠ ⊥ → L ≤ H := by
  have pp : p.Prime := Fact.out
  refine ⟨ne_bot_of_prime_card L (hL ▸ pp), fun H hH => ?_⟩
  obtain ⟨h, hh, h1⟩ := H.bot_or_exists_ne_one.resolve_left hH
  obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp hG h
  have j0 : j ≠ 0 := fun c => h1 (orderOf_eq_one_iff.mp (by rw [hj, c, pow_zero]))
  have o : orderOf (h ^ p ^ (j - 1)) = p := by
    have e : p ^ j = p ^ (j - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr j0)]
    rw [orderOf_pow_of_dvd (pow_ne_zero _ pp.ne_zero) (hj ▸ e ▸ dvd_mul_right _ _), hj, e,
      Nat.mul_div_cancel_left _ (pow_pos pp.pos _)]
  rw [← u (Subgroup.zpowers (h ^ p ^ (j - 1))) (by rw [Nat.card_zpowers, o]),
    Subgroup.zpowers_le]
  exact pow_mem hh _

theorem least_iff (G : Type*) [Group G] : HasLeast G ↔
    ∃ p : ℕ, p.Prime ∧ Nontrivial G ∧ IsPGroup p G ∧ ∃! L : Subgroup G, Nat.card L = p := by
  constructor
  · rintro ⟨L, hL, least⟩
    obtain ⟨g, hg, g1⟩ := L.bot_or_exists_ne_one.resolve_left hL
    have below : ∀ x : G, x ≠ 1 → L ≤ Subgroup.zpowers x := fun x hx =>
      least _ (ne_bot_of_mem (Subgroup.mem_zpowers x) hx)
    have gfin : orderOf g ≠ 0 := by
      intro c
      have inj := injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp c)
      have g2 : g ^ (2 : ℤ) ≠ 1 := fun d => by
        have := inj (a₁ := 2) (a₂ := 0) (by simpa using d)
        omega
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (below _ g2 hg)
      rw [← zpow_mul] at hk
      have := inj (a₁ := 2 * k) (a₂ := 1) (by simpa using hk)
      omega
    have fin : ∀ x : G, orderOf x ≠ 0 := by
      intro x c
      have x1 : x ≠ 1 := fun d => by rw [d, orderOf_one] at c; exact one_ne_zero c
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (below x x1 hg)
      have k0 : k ≠ 0 := fun d => g1 (by rw [← hk, d, zpow_zero])
      have inj := injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp c)
      have : x ^ (k * (orderOf g : ℤ)) = x ^ (0 : ℤ) := by
        rw [zpow_mul, hk, zpow_natCast, pow_orderOf_eq_one, zpow_zero]
      rcases mul_eq_zero.mp (inj this) with d | d
      · exact k0 d
      · exact gfin (by exact_mod_cast d)
    have small : ∀ (x : G) (q : ℕ), q.Prime → q ∣ orderOf x → Nat.card L = q := by
      intro x q qp d
      have o : orderOf (x ^ (orderOf x / q)) = q := orderOf_pow_orderOf_div (fin x) d
      have x1 : x ^ (orderOf x / q) ≠ 1 := fun c => by
        rw [c, orderOf_one] at o; exact qp.ne_one o.symm
      have c : Nat.card (Subgroup.zpowers (x ^ (orderOf x / q))) = q := by
        rw [Nat.card_zpowers, o]
      rw [eq_of_le_prime hL (below _ x1) (c.symm ▸ qp), c]
    obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (fun c => g1 (orderOf_eq_one_iff.mp c))
    have cL : Nat.card L = p := small g p pp pd
    refine ⟨p, pp, ⟨⟨g, 1, g1⟩⟩, ?_, L, cL, fun M hM => ?_⟩
    · have : Fact p.Prime := ⟨pp⟩
      refine IsPGroup.iff_orderOf.mpr fun x => ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (fin x)
        fun {q} qp d => (small x q qp d).symm.trans cL⟩
    · have le : L ≤ M := least M (ne_bot_of_prime_card M (hM ▸ pp))
      exact (eq_of_le_prime hL le (hM ▸ pp)).symm
  · rintro ⟨p, pp, _, hG, L, hL, u⟩
    have : Fact p.Prime := ⟨pp⟩
    exact ⟨L, least_of_unique p hG L hL u⟩

theorem central_of_unique (G : Type*) [Group G] (p : ℕ) (pp : p.Prime) (hG : IsPGroup p G)
    (L : Subgroup G) (hL : Nat.card L = p) (u : ∀ M : Subgroup G, Nat.card M = p → M = L) :
    L ≤ Subgroup.center G := by
  have : Fact p.Prime := ⟨pp⟩
  have nL : L.Normal := ⟨fun x hx g => by
    have e : L.map (MulAut.conj g).toMonoidHom = L :=
      u _ ((Nat.card_congr (L.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm.trans
        hL)
    have : (MulAut.conj g) x ∈ L.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
    rwa [e] at this⟩
  have : Finite L := Nat.finite_of_card_ne_zero (hL ▸ pp.ne_zero)
  have : IsCyclic L := isCyclic_of_prime_card hL
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  let φ : G →* MulAut L := MulAut.conjNormal
  have d1 : orderOf (φ g) ∣ p - 1 := by
    have := orderOf_dvd_natCard (φ g)
    rwa [IsCyclic.card_mulAut, hL, Nat.totient_prime pp] at this
  obtain ⟨j, hj⟩ := IsPGroup.iff_orderOf.mp hG g
  have d2 : orderOf (φ g) ∣ p ^ j := hj ▸ orderOf_map_dvd φ g
  have co : Nat.Coprime (p ^ j) (p - 1) := by
    apply Nat.Coprime.pow_left
    exact (Nat.coprime_self_sub_right pp.one_le).mpr (Nat.coprime_one_right p)
  have : φ g = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes co d2 d1)
  have e := congrArg (fun f : MulAut L => ((f ⟨x, hx⟩ : L) : G)) this
  simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at e
  exact mul_inv_eq_iff_eq_mul.mp e

theorem cyclic_test (G : Type*) [Group G] [IsCyclic G] [Finite G] :
    HasLeast G ↔ IsPrimePow (Nat.card G) := by
  rw [least_iff, isPrimePow_nat_iff]
  constructor
  · rintro ⟨p, pp, nt, hG, _⟩
    have : Fact p.Prime := ⟨pp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    refine ⟨p, k, pp, Nat.pos_of_ne_zero fun c => ?_, hk.symm⟩
    rw [c, pow_zero] at hk
    exact (Finite.one_lt_card (α := G)).ne' hk
  · rintro ⟨p, k, pp, k0, hk⟩
    have : Fact p.Prime := ⟨pp⟩
    have nt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (hk ▸ one_lt_pow₀ pp.one_lt k0.ne')
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hk ▸ dvd_pow_self p k0.ne')
    have uniq : ∀ H K : Subgroup G, Nat.card H = p → Nat.card K = p → H = K := by
      have : Fintype G := Fintype.ofFinite G
      classical
      let S : Finset G := Finset.univ.filter (fun a => a ^ p = 1)
      have le : S.card ≤ p := IsCyclic.card_pow_eq_one_le pp.pos
      have all : ∀ H : Subgroup G, Nat.card H = p → (H : Set G).toFinset = S := by
        intro H hH
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · rw [Set.mem_toFinset] at hx
          have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
          rw [hH] at h1
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact congrArg Subtype.val h1
        · rw [Set.toFinset_card]
          rw [Nat.card_eq_fintype_card] at hH
          exact le.trans hH.ge
      intro H K hH hK
      exact SetLike.coe_injective (Set.toFinset_inj.mp ((all H hH).trans (all K hK).symm))
    have c : Nat.card (Subgroup.zpowers g) = p := by rw [Nat.card_zpowers, hg]
    exact ⟨p, pp, nt, IsPGroup.of_card hk.symm, Subgroup.zpowers g, c, fun M hM => uniq M _ hM c⟩

theorem card_two (G : Type*) [Group G] :
    Nat.card {H : Subgroup G // Nat.card H = 2} = Nat.card {g : G // g ≠ 1 ∧ g * g = 1} := by
  have o : ∀ g : {g : G // g ≠ 1 ∧ g * g = 1}, orderOf g.1 = 2 := fun g =>
    orderOf_eq_prime (by rw [pow_two]; exact g.2.2) g.2.1
  let F : {g : G // g ≠ 1 ∧ g * g = 1} → {H : Subgroup G // Nat.card H = 2} := fun g =>
    ⟨Subgroup.zpowers g.1, by rw [Nat.card_zpowers, o]⟩
  refine (Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)).symm
  · intro a b h
    have e : Subgroup.zpowers a.1 = Subgroup.zpowers b.1 := congrArg Subtype.val h
    have m : b.1 ∈ Subgroup.zpowers a.1 := e ▸ Subgroup.mem_zpowers b.1
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp m
    rw [← zpow_mod_orderOf, o] at hk
    rcases Int.emod_two_eq_zero_or_one k with c | c
    · rw [Nat.cast_ofNat, c, zpow_zero] at hk
      exact absurd hk.symm b.2.1
    · rw [Nat.cast_ofNat, c, zpow_one] at hk
      exact Subtype.ext hk
  · rintro ⟨H, hH⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have nb : H ≠ ⊥ := ne_bot_of_prime_card H (hH ▸ Nat.prime_two)
    obtain ⟨x, hx, x1⟩ := H.bot_or_exists_ne_one.resolve_left nb
    have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    rw [hH] at h1
    have h2 : x * x = 1 := by rw [← pow_two]; exact congrArg Subtype.val h1
    refine ⟨⟨x, x1, h2⟩, Subtype.ext ?_⟩
    exact eq_of_le_prime (ne_bot_of_mem (Subgroup.mem_zpowers x) x1) (Subgroup.zpowers_le.mpr hx)
      (by rw [hH]; exact Nat.prime_two)

theorem no_least_of_count (G : Type*) [Group G] (n : ℕ) (hn : 1 < n)
    (h : Nat.card {H : Subgroup G // Nat.card H = 2} = n) : ¬ HasLeast G := by
  have : Finite {H : Subgroup G // Nat.card H = 2} := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial {H : Subgroup G // Nat.card H = 2} :=
    Finite.one_lt_card_iff_nontrivial.mp (h ▸ hn)
  obtain ⟨⟨H, hH⟩, ⟨K, hK⟩, ne⟩ := exists_pair_ne {H : Subgroup G // Nat.card H = 2}
  exact no_least_of_two H K (hH ▸ Nat.prime_two) (hK ▸ Nat.prime_two)
    (fun c => ne (Subtype.ext c))

/-- The Prüfer `2`-group, as the `2`-power roots of unity in `ℂ`. -/
abbrev Prufer : Subgroup ℂˣ := CommGroup.primaryComponent ℂˣ 2

theorem prufer_facts : Infinite Prufer ∧ HasLeast Prufer ∧
    ∃ L : Subgroup Prufer, Nat.card L = 2 ∧ ∀ H : Subgroup Prufer, H ≠ ⊥ → L ≤ H := by
  have pg : IsPGroup 2 Prufer := fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩
  have unit : ∀ n : ℕ, ∃ z : Prufer, orderOf z = 2 ^ n := by
    intro n
    obtain ⟨u, o⟩ : ∃ u : ℂˣ, orderOf u = 2 ^ n := by
      have h := Complex.isPrimitiveRoot_exp (2 ^ n) (pow_ne_zero _ two_ne_zero)
      exact ⟨_, (h.isUnit_unit (pow_ne_zero _ two_ne_zero)).eq_orderOf.symm⟩
    have mem : u ∈ Prufer :=
      CommGroup.mem_primaryComponent.mpr ⟨n, o ▸ pow_orderOf_eq_one u⟩
    exact ⟨⟨u, mem⟩, (Subgroup.orderOf_coe (⟨u, mem⟩ : Prufer)).symm.trans o⟩
  have inf : Infinite Prufer := by
    refine not_finite_iff_infinite.mp fun _ => ?_
    obtain ⟨z, hz⟩ := unit (Nat.card Prufer)
    have := orderOf_le_card (G := Prufer) (x := z)
    rw [hz] at this
    exact absurd this (not_le.mpr (Nat.lt_two_pow_self))
  have m1 : (-1 : ℂˣ) ∈ Prufer := by
    exact ⟨1, by simp⟩
  let m : Prufer := ⟨-1, m1⟩
  have om : orderOf m = 2 := by
    refine (Subgroup.orderOf_coe m).symm.trans ?_
    show orderOf (-1 : ℂˣ) = 2
    refine orderOf_eq_prime (by simp) (fun c => ?_)
    have := congrArg Units.val c
    norm_num at this
  have cm : Nat.card (Subgroup.zpowers m) = 2 := by rw [Nat.card_zpowers, om]
  have uniq : ∀ M : Subgroup Prufer, Nat.card M = 2 → M = Subgroup.zpowers m := by
    intro M hM
    have nb : M ≠ ⊥ := ne_bot_of_prime_card M (hM ▸ Nat.prime_two)
    obtain ⟨x, hx, x1⟩ := M.bot_or_exists_ne_one.resolve_left nb
    have h1 : (⟨x, hx⟩ : M) ^ Nat.card M = 1 := pow_card_eq_one'
    rw [hM] at h1
    have h2 : x ^ 2 = 1 := congrArg Subtype.val h1
    have h3 : ((x : ℂˣ) : ℂ) ^ 2 = 1 := by
      have := congrArg (fun y : Prufer => ((y : ℂˣ) : ℂ)) h2
      simpa using this
    have xm : x = m := by
      rcases sq_eq_one_iff.mp h3 with c | c
      · exact absurd (Subtype.ext (Units.ext c)) x1
      · exact Subtype.ext (Units.ext (by simpa [m] using c))
    have le : Subgroup.zpowers m ≤ M := Subgroup.zpowers_le.mpr (xm ▸ hx)
    exact (eq_of_le_prime (ne_bot_of_prime_card _ (cm.symm ▸ Nat.prime_two)) le
      (hM ▸ Nat.prime_two)).symm
  have least := least_of_unique 2 pg _ cm uniq
  exact ⟨inf, ⟨_, least⟩, _, cm, least.2⟩

theorem int_facts :
    (∀ L : Subgroup (Multiplicative ℤ), L ≠ ⊥ → ∃ H : Subgroup (Multiplicative ℤ), H ≠ ⊥ ∧ H < L) ∧
    ¬ HasLeast (Multiplicative ℤ) ∧ ∀ p : ℕ, p.Prime → ¬ IsPGroup p (Multiplicative ℤ) := by
  have smaller : ∀ L : Subgroup (Multiplicative ℤ), L ≠ ⊥ →
      ∃ H : Subgroup (Multiplicative ℤ), H ≠ ⊥ ∧ H < L := by
    intro L hL
    obtain ⟨g, hg, g1⟩ := L.bot_or_exists_ne_one.resolve_left hL
    have g0 : Multiplicative.toAdd g ≠ 0 := fun c => g1 (toAdd_eq_zero.mp c)
    refine ⟨Subgroup.zpowers (g ^ 2), ne_bot_of_mem (Subgroup.mem_zpowers _) (fun c => ?_),
      lt_of_le_of_ne (Subgroup.zpowers_le.mpr (pow_mem hg 2)) (fun c => ?_)⟩
    · have := congrArg Multiplicative.toAdd c
      simp at this
      exact g0 this
    · rw [← c] at hg
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
      have := congrArg Multiplicative.toAdd hk
      simp at this
      have h2 : (k * 2 - 1) * Multiplicative.toAdd g = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with d | d
      · omega
      · exact g0 d
  refine ⟨smaller, ?_, ?_⟩
  · rintro ⟨L, hL, h⟩
    obtain ⟨H, hH, lt⟩ := smaller L hL
    exact not_le_of_gt lt (h H hH)
  · intro p pp hp
    obtain ⟨k, hk⟩ := hp (Multiplicative.ofAdd 1)
    have := congrArg Multiplicative.toAdd hk
    simp at this
    exact pp.ne_zero this.1

/-- x.grp.order.poset.13.solution -/
theorem poset_thirteen :
    -- cyclic groups `C_n`
    (∀ n : ℕ, 0 < n → (HasLeast (Multiplicative (ZMod n)) ↔ IsPrimePow n ∧ 1 < n)) ∧
    -- `V₄`, `S₃`, `D₄`, `Q₈`
    (Nat.card {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) // Nat.card H = 2} = 3 ∧
      ¬ HasLeast (Multiplicative (ZMod 2 × ZMod 2))) ∧
    ((∃ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 2) ∧
      (∃ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 3) ∧ ¬ HasLeast (Equiv.Perm (Fin 3))) ∧
    (Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} = 5 ∧
      ¬ HasLeast (DihedralGroup 4)) ∧
    (HasLeast (QuaternionGroup 2) ∧
      (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → Subgroup.zpowers (.a 2) ≤ H) ∧
      (Subgroup.zpowers (.a 2 : QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, .a 2}) ∧
    -- the theorem, for every group (in particular every finite one)
    (∀ (G : Type u) [Group G], HasLeast G ↔
      ∃ p : ℕ, p.Prime ∧ Nontrivial G ∧ IsPGroup p G ∧ ∃! L : Subgroup G, Nat.card L = p) ∧
    -- the least subgroup is central
    (∀ (G : Type u) [Group G] (p : ℕ), p.Prime → IsPGroup p G → ∀ L : Subgroup G,
      Nat.card L = p → (∀ M : Subgroup G, Nat.card M = p → M = L) → L ≤ Subgroup.center G) ∧
    -- what is known about the finite groups
    (∀ (G : Type u) [Group G] [Finite G] (p n : ℕ) [Fact p.Prime], 1 ≤ n → Nat.card G = p ^ n →
      ((∃! P : Subgroup G, Nat.card P = p) ↔
        IsCyclic G ∨ p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))))) ∧
    -- the Prüfer `2`-group and `ℤ`
    (Infinite Prufer ∧ HasLeast Prufer ∧
      ∃ L : Subgroup Prufer, Nat.card L = 2 ∧ ∀ H : Subgroup Prufer, H ≠ ⊥ → L ≤ H) ∧
    ((∀ L : Subgroup (Multiplicative ℤ), L ≠ ⊥ →
        ∃ H : Subgroup (Multiplicative ℤ), H ≠ ⊥ ∧ H < L) ∧
      ¬ HasLeast (Multiplicative ℤ) ∧ ∀ p : ℕ, p.Prime → ¬ IsPGroup p (Multiplicative ℤ)) := by
  have v : Nat.card {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) // Nat.card H = 2} = 3 := by
    rw [card_two, Nat.card_eq_fintype_card]; decide
  have d : Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 2} = 5 := by
    rw [card_two, Nat.card_eq_fintype_card]; decide
  have q : Nat.card {H : Subgroup (QuaternionGroup 2) // Nat.card H = 2} = 1 := by
    rw [card_two, Nat.card_eq_fintype_card]; decide
  have o2 : orderOf (.a 2 : QuaternionGroup 2) = 2 := orderOf_eq_prime (by decide) (by decide)
  have c2 : Nat.card (Subgroup.zpowers (.a 2 : QuaternionGroup 2)) = 2 := by
    rw [Nat.card_zpowers, o2]
  have ql := least_of_unique (G := QuaternionGroup 2) 2
    (IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card]; decide))
    _ c2 (fun M hM => by
      have := (Nat.card_eq_one_iff_unique.mp q).1
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨M, hM⟩ : {H : Subgroup (QuaternionGroup 2) // Nat.card H = 2})
          ⟨_, c2⟩))
  refine ⟨?_, ⟨v, no_least_of_count _ 3 (by omega) v⟩, ?_, ⟨d, no_least_of_count _ 5 (by omega) d⟩,
    ⟨⟨_, ql⟩, ql.2, ?_⟩, fun G _ => least_iff G, fun G _ p pp h L => central_of_unique G p pp h L,
    fun G _ _ p n _ hn hc =>
      (Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Classification.certificate hn hc).1,
    prufer_facts, int_facts⟩
  · intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    have c : Nat.card (Multiplicative (ZMod n)) = n := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [cyclic_test, c]
    exact ⟨fun h => ⟨h, h.one_lt⟩, fun h => h.1⟩
  · have a : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
    have b : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2)) = 3 := by
      rw [Nat.card_zpowers, orderOf_eq_prime (p := 3) (by decide) (by decide)]
    refine ⟨⟨_, a⟩, ⟨_, b⟩, no_least_of_two _ _ (a.symm ▸ Nat.prime_two)
      (b.symm ▸ Nat.prime_three) (fun c => ?_)⟩
    rw [c, b] at a
    omega
  · ext x
    constructor
    · rintro hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [← zpow_mod_orderOf, o2] at hk
      rcases Int.emod_two_eq_zero_or_one k with c | c
      · rw [Nat.cast_ofNat, c, zpow_zero] at hk
        exact Or.inl hk.symm
      · rw [Nat.cast_ofNat, c, zpow_one] at hk
        exact Or.inr hk.symm
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _

/-! ### Linear extensions -/

def dv : Fin 6 → ℕ := ![1, 2, 3, 4, 6, 12]

/-- The linear extensions of the divisors of `12`. -/
def lin : Finset (Equiv.Perm (Fin 6)) :=
  Finset.univ.filter (fun e => ∀ i j, dv (e i) ∣ dv (e j) → dv (e i) ≠ dv (e j) → i < j)

theorem lin_card : lin.card = 5 := by decide +kernel
theorem lin_ends : ∀ e ∈ lin, dv (e 0) = 1 ∧ dv (e 5) = 12 := by decide +kernel
theorem lin_two : (lin.filter (fun e => dv (e 1) = 2)).card = 3 := by decide +kernel
theorem lin_three : (lin.filter (fun e => dv (e 1) = 3)).card = 2 := by decide +kernel
theorem lin_next : ∀ e ∈ lin, dv (e 1) = 3 → dv (e 2) = 2 := by decide +kernel

/-- x.grp.order.poset.15.solution -/
theorem poset_fifteen :
    (∀ (P : Type u) [PartialOrder P] [Finite P],
      ∃ e : Fin (Nat.card P) ≃ P, ∀ i j, e i < e j → i < j) ∧
    (∀ x : ℕ, x ∈ Nat.divisors 12 → 1 ∣ x ∧ x ∣ 12) ∧
    -- `dv` lists the divisors; `e ∈ lin` lists `dv (e 0), ..., dv (e 5)` as a linear extension
    (Finset.univ.image dv = Nat.divisors 12 ∧ Function.Injective dv ∧
     lin.card = 5 ∧ (∀ e ∈ lin, dv (e 0) = 1 ∧ dv (e 5) = 12) ∧
     (lin.filter (fun e => dv (e 1) = 2)).card = 3 ∧
     (lin.filter (fun e => dv (e 1) = 3)).card = 2 ∧
     (∀ e ∈ lin, dv (e 1) = 3 → dv (e 2) = 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P _ _
    have : Fintype P := Fintype.ofFinite P
    have : Fintype (LinearExtension P) := this
    let m : Fin (Nat.card P) ≃o LinearExtension P :=
      monoEquivOfFin (LinearExtension P)
        (Nat.card_eq_fintype_card (α := LinearExtension P)).symm
    refine ⟨m.toEquiv, fun i j h => ?_⟩
    have hm : Monotone (toLinearExtension (α := P)) := OrderHom.monotone _
    have h1 : m i ≤ m j := hm h.le
    have h2 : i ≠ j := fun c => by rw [c] at h; exact lt_irrefl _ h
    exact lt_of_le_of_ne (m.le_iff_le.mp h1) h2
  · intro x hx
    exact ⟨one_dvd _, Nat.dvd_of_mem_divisors hx⟩
  · exact ⟨by decide, by decide, lin_card, lin_ends, lin_two, lin_three, lin_next⟩

/-! ### Down-sets -/

/-- Down-sets and antichains of a finite poset correspond. -/
noncomputable def downSetsAntichains (P : Type u) [PartialOrder P] [Finite P] :
    LowerSet P ≃ {A : Set P // IsAntichain (· ≤ ·) A} where
  toFun D := ⟨{x | Maximal (· ∈ D) x}, fun _ ha _ hb hne hab => hne (ha.eq_of_le hb.1 hab)⟩
  invFun A := lowerClosure A.1
  left_inv D := by
    ext x
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hxa⟩
      exact D.lower hxa ha.1
    · intro hx
      have fin : (D : Set P).Finite := Set.toFinite _
      obtain ⟨m, hxm, hm⟩ := fin.exists_le_maximal hx
      exact ⟨m, hm, hxm⟩
  right_inv A := by
    apply Subtype.ext
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨a, ha, hxa⟩ := mem_lowerClosure.mp h.1
      have : x = a := le_antisymm hxa (h.2 (mem_lowerClosure.mpr ⟨a, ha, le_rfl⟩) hxa)
      exact this ▸ ha
    · intro hx
      refine ⟨mem_lowerClosure.mpr ⟨x, hx, le_rfl⟩, fun y hy hxy => ?_⟩
      obtain ⟨a, ha, hya⟩ := mem_lowerClosure.mp hy
      have : x = a := by
        by_contra c
        exact A.2 hx ha c (hxy.trans hya)
      exact this ▸ hya

theorem card_downsets_chain (n : ℕ) : Nat.card (LowerSet (Fin n)) = n + 1 := by
  rw [Nat.card_congr (downSetsAntichains (Fin n))]
  have e : Option (Fin n) ≃ {A : Set (Fin n) // IsAntichain (· ≤ ·) A} := by
    refine Equiv.ofBijective (fun o => ⟨{x | o = some x}, ?_⟩) ⟨?_, ?_⟩
    · intro a ha b hb hne _
      exact hne (Option.some.inj (ha.symm.trans hb))
    · intro a b h
      have h' : ∀ x, a = some x ↔ b = some x := fun x =>
        Set.ext_iff.mp (congrArg Subtype.val h) x
      exact Option.ext h'
    · rintro ⟨A, hA⟩
      by_cases h : A.Nonempty
      · obtain ⟨a, ha⟩ := h
        refine ⟨some a, Subtype.ext ?_⟩
        ext x
        constructor
        · intro c
          exact (Option.some.inj c) ▸ ha
        · intro hx
          by_contra c
          have c' : a ≠ x := fun d => c (congrArg some d)
          rcases le_total a x with l | l
          · exact hA ha hx c' l
          · exact hA hx ha c'.symm l
      · refine ⟨none, Subtype.ext ?_⟩
        ext x
        constructor
        · intro c; exact absurd c (by simp)
        · intro hx; exact absurd ⟨x, hx⟩ h
  rw [← Nat.card_congr e]
  simp

/-- x.grp.order.poset.16.solution -/
theorem poset_sixteen :
    (∀ n : ℕ, Nat.card (LowerSet (Fin n)) = n + 1) ∧
    (∀ (n : ℕ) (D : LowerSet (Fin n)), ∃ k ≤ n, ∀ x : Fin n, x ∈ D ↔ x.val < k) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P], (∀ a b : P, a ≤ b → a = b) →
      Nat.card (LowerSet P) = 2 ^ Nat.card P) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P],
      ∃ e : LowerSet P ≃ {A : Set P // IsAntichain (· ≤ ·) A},
        ∀ D, (e D).1 = {x | Maximal (· ∈ D) x} ∧ lowerClosure (e D).1 = D) ∧
    (let V := Nat.divisors 12
     let downs := V.powerset.filter (fun D => ∀ x ∈ D, ∀ y ∈ V, y ∣ x → y ∈ D)
     let anti := V.powerset.filter (fun A => ∀ x ∈ A, ∀ y ∈ A, x ∣ y → x = y)
     downs.card = 10 ∧ anti.card = 10 ∧ (anti.filter (fun A => A.card = 0)).card = 1 ∧
     (anti.filter (fun A => A.card = 1)).card = 6 ∧
     anti.filter (fun A => A.card = 2) = {{2, 3}, {3, 4}, {4, 6}} ∧
     ∀ A ∈ anti, A.card ≤ 2) ∧
    (∀ d n : ℕ, 0 < n → d ∣ n →
      Set.BijOn (fun x => x / d) {x | d ∣ x ∧ x ∣ n} {e | e ∣ n / d} ∧
      ∀ x y : ℕ, d ∣ x → x ∣ n → d ∣ y → y ∣ n → (x ∣ y ↔ x / d ∣ y / d)) := by
  refine ⟨card_downsets_chain, ?_, ?_, ?_, by decide +kernel, ?_⟩
  · intro n D
    classical
    let S : Finset (Fin n) := Finset.univ.filter (· ∈ D)
    refine ⟨S.card, (Finset.card_le_univ S).trans (by simp), fun x => ?_⟩
    constructor
    · intro hx
      have : Finset.Iic x ⊆ S := fun y hy => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact D.lower (Finset.mem_Iic.mp hy) hx
      have := Finset.card_le_card this
      rw [Fin.card_Iic] at this
      omega
    · intro hx
      by_contra c
      have : S ⊆ Finset.Iio x := fun y hy => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_Iio]
        by_contra l
        exact c (D.lower (not_lt.mp l) hy)
      have := Finset.card_le_card this
      rw [Fin.card_Iio] at this
      omega
  · intro P _ _ h
    have e : LowerSet P ≃ Set P :=
      { toFun := fun D => (D : Set P)
        invFun := fun A => ⟨A, fun a b hba ha => by rw [h b a hba]; exact ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : Fintype P := Fintype.ofFinite P
    classical
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
  · intro P _ _
    exact ⟨downSetsAntichains P, fun D =>
      ⟨rfl, (downSetsAntichains P).symm_apply_apply D⟩⟩
  · intro d n hn hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have key : ∀ x y : ℕ, d ∣ x → d ∣ y → (x ∣ y ↔ x / d ∣ y / d) := by
      rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      rw [Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0,
        Nat.mul_dvd_mul_iff_left hd0]
    refine ⟨⟨?_, ?_, ?_⟩, fun x y hx _ hy _ => key x y hx hy⟩
    · rintro x ⟨hx, hxn⟩
      exact (key x n hx hd).mp hxn
    · rintro x ⟨hx, _⟩ y ⟨hy, _⟩ h
      simp only at h
      rw [← Nat.div_mul_cancel hx, ← Nat.div_mul_cancel hy, h]
    · intro e he
      have h1 : d * e ∣ n := by
        have := Nat.mul_dvd_mul_left d he
        rwa [Nat.mul_div_cancel' hd] at this
      exact ⟨d * e, ⟨dvd_mul_right _ _, h1⟩, Nat.mul_div_cancel_left _ hd0⟩

/-! ### Self-dual posets -/

/-- Masks ordered by inclusion of their sets of bits. -/
def Msk (L : List ℕ) := {m : ℕ // m ∈ L}

instance (L : List ℕ) : PartialOrder (Msk L) where
  le a b := a.1 &&& b.1 = a.1
  le_refl a := Nat.and_self _
  le_trans a b c hab hbc := by
    show a.1 &&& c.1 = a.1
    have h1 : a.1 &&& b.1 = a.1 := hab
    have h2 : b.1 &&& c.1 = b.1 := hbc
    calc a.1 &&& c.1 = a.1 &&& b.1 &&& c.1 := by rw [h1]
      _ = a.1 := by rw [Nat.and_assoc, h2, h1]
  le_antisymm a b hab hba := by
    have h1 : a.1 &&& b.1 = a.1 := hab
    have h2 : b.1 &&& a.1 = b.1 := hba
    exact Subtype.ext (by rw [← h1, Nat.and_comm, h2])

def closedMask (n : ℕ) (T : List (List ℕ)) (m : ℕ) : Bool :=
  m.testBit 0 && (List.range n).all (fun i => !m.testBit i ||
    (List.range n).all (fun j => !m.testBit j || m.testBit ((T.getD i []).getD j 0)))

theorem subgroup_iso (G : Type*) [Group G] [Finite G] (n : ℕ) (e : Fin n → G)
    (he : Function.Bijective e) (h0 : ∀ i : Fin n, i.val = 0 → e i = 1) (hn : 0 < n)
    (T : List (List ℕ))
    (hT : ∀ i j : Fin n, ∃ h : (T.getD i.val []).getD j.val 0 < n,
      e ⟨_, h⟩ = e i * e j)
    (L : List ℕ) (hL : (List.range (2 ^ n)).filter (closedMask n T) = L) :
    ∃ f : Subgroup G ≃o Msk L, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ n - 1 := by
  classical
  have memL : ∀ m, m ∈ L ↔ m < 2 ^ n ∧ closedMask n T m = true := by
    intro m; rw [← hL, List.mem_filter, List.mem_range]
  let mask : Subgroup G → ℕ := fun H => Nat.ofBits (fun i => decide (e i ∈ H))
  have bit : ∀ (H : Subgroup G) (i : ℕ) (h : i < n),
      (mask H).testBit i = decide (e ⟨i, h⟩ ∈ H) := by
    intro H i h; simp only [mask]; rw [Nat.testBit_ofBits]; simp [h]
  have closed : ∀ H, mask H ∈ L := by
    intro H
    rw [memL]
    refine ⟨Nat.ofBits_lt_two_pow _, ?_⟩
    unfold closedMask
    rw [Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [bit H 0 hn, h0 _ rfl]; simp [one_mem]
    · rw [List.mem_range] at hi
      rw [Bool.or_eq_true, List.all_eq_true]
      by_cases a : e ⟨i, hi⟩ ∈ H
      · right
        intro j hj
        rw [List.mem_range] at hj
        rw [Bool.or_eq_true]
        by_cases b : e ⟨j, hj⟩ ∈ H
        · right
          obtain ⟨h, q⟩ := hT ⟨i, hi⟩ ⟨j, hj⟩
          rw [bit H _ h, q]
          simpa using mul_mem a b
        · left; rw [bit H j hj]; simpa using b
      · left; rw [bit H i hi]; simpa using a
  have le_iff : ∀ H K : Subgroup G, mask H &&& mask K = mask H ↔ H ≤ K := by
    intro H K
    constructor
    · intro h x hx
      obtain ⟨⟨i, hi⟩, rfl⟩ := he.2 x
      have := congrArg (fun m => m.testBit i) h
      simp only [Nat.testBit_and] at this
      rw [bit H i hi, bit K i hi] at this
      simpa [hx] using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < n
      · rw [bit H i hi, bit K i hi]
        by_cases a : e ⟨i, hi⟩ ∈ H
        · simp [a, h a]
        · simp [a]
      · have : (mask H).testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.ofBits_lt_two_pow _)
            (Nat.pow_le_pow_right two_pos (not_lt.mp hi)))
        simp [this]
  have surj : ∀ m ∈ L, ∃ H : Subgroup G, mask H = m := by
    intro m hm
    rw [memL] at hm
    obtain ⟨hlt, hc⟩ := hm
    unfold closedMask at hc
    rw [Bool.and_eq_true, List.all_eq_true] at hc
    let S : Set G := {x | ∃ i : Fin n, m.testBit i.val = true ∧ e i = x}
    have one : (1 : G) ∈ S := ⟨⟨0, hn⟩, hc.1, h0 _ rfl⟩
    have mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S := by
      rintro a b ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      obtain ⟨h, q⟩ := hT i j
      have h1 := hc.2 i.val (List.mem_range.mpr i.2)
      rw [hi] at h1
      simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h1
      have h2 := h1 j.val (List.mem_range.mpr j.2)
      rw [hj] at h2
      exact ⟨⟨_, h⟩, by simpa using h2, q⟩
    let M : Submonoid G := ⟨⟨S, fun ha hb => mul _ _ ha hb⟩, one⟩
    have pw : ∀ x ∈ M, ∀ k : ℕ, x ^ k ∈ M := fun x hx k => pow_mem hx k
    let H : Subgroup G :=
      { M with
        inv_mem' := fun {x} hx => by
          have o : 0 < orderOf x := orderOf_pos x
          have : x⁻¹ = x ^ (orderOf x - 1) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_succ', Nat.sub_add_cancel o, pow_orderOf_eq_one]
          show x⁻¹ ∈ M
          rw [this]; exact pw x hx _ }
    refine ⟨H, Nat.eq_of_testBit_eq fun i => ?_⟩
    by_cases hi : i < n
    · rw [bit H i hi]
      have : e ⟨i, hi⟩ ∈ H ↔ m.testBit i = true := by
        constructor
        · rintro ⟨j, hj, q⟩
          have := he.1 q
          subst this; exact hj
        · exact fun h => ⟨⟨i, hi⟩, h, rfl⟩
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact this
    · have p : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.mp hi)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.ofBits_lt_two_pow _) p),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt p)]
  let F : Subgroup G → Msk L := fun H => ⟨mask H, closed H⟩
  have bij : Function.Bijective F := by
    refine ⟨fun H K h => ?_, fun m => ?_⟩
    · have q : mask H = mask K := congrArg Subtype.val h
      exact le_antisymm ((le_iff H K).mp (by rw [q, Nat.and_self]))
        ((le_iff K H).mp (by rw [q, Nat.and_self]))
    · obtain ⟨H, h⟩ := surj m.1 m.2
      exact ⟨H, Subtype.ext h⟩
  refine ⟨⟨Equiv.ofBijective F bij, fun {H K} => le_iff H K⟩, ?_, ?_⟩
  · show mask ⊥ = 1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    by_cases hi : i < n
    · rw [bit ⊥ i hi, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Subgroup.mem_bot]
      constructor
      · intro h
        have : (⟨i, hi⟩ : Fin n) = ⟨0, hn⟩ := he.1 (h.trans (h0 _ rfl).symm)
        exact (congrArg Fin.val this).symm
      · exact fun h => h0 _ h.symm
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.ofBits_lt_two_pow _)
        (Nat.pow_le_pow_right two_pos (not_lt.mp hi)))]
      symm; rw [decide_eq_false_iff_not]; omega
  · show mask ⊤ = 2 ^ n - 1
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · rw [bit ⊤ i hi]; simp [hi]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.ofBits_lt_two_pow _)
        (Nat.pow_le_pow_right two_pos (not_lt.mp hi)))]
      symm; rw [decide_eq_false_iff_not]; exact hi

/-- Self-duality of the subgroup poset from an order-reversing involution of the masks. -/
theorem dual_of {G : Type*} [Group G] {L : List ℕ} (f : Subgroup G ≃o Msk L) (g : ℕ → ℕ)
    (h : (∀ a ∈ L, g a ∈ L ∧ g (g a) = a) ∧
      ∀ a ∈ L, ∀ b ∈ L, (a &&& b = a ↔ g b &&& g a = g b)) :
    Nonempty (Subgroup G ≃o (Subgroup G)ᵒᵈ) := by
  let d : Msk L ≃o (Msk L)ᵒᵈ :=
    { toFun := fun a => OrderDual.toDual ⟨g a.1, (h.1 a.1 a.2).1⟩
      invFun := fun a => ⟨g (OrderDual.ofDual a).1, (h.1 _ (OrderDual.ofDual a).2).1⟩
      left_inv := fun a => Subtype.ext (h.1 a.1 a.2).2
      right_inv := fun a => Subtype.ext (h.1 _ (OrderDual.ofDual a).2).2
      map_rel_iff' := fun {a b} => (h.2 a.1 a.2 b.1 b.2).symm }
  exact ⟨(f.trans d).trans f.symm.dual⟩

theorem card_msk (L : List ℕ) (hL : L.Nodup) (p : ℕ → Prop) [DecidablePred p] :
    Nat.card {m : Msk L // p m.1} = (L.filter (fun m => decide (p m))).length := by
  have e : {m : Msk L // p m.1} ≃ {m // m ∈ (L.filter (fun m => decide (p m))).toFinset} :=
    { toFun := fun m => ⟨m.1.1, by
        rw [List.mem_toFinset, List.mem_filter]; exact ⟨m.1.2, by simpa using m.2⟩⟩
      invFun := fun m => by
        have := List.mem_filter.mp (List.mem_toFinset.mp m.2)
        exact ⟨⟨m.1, this.1⟩, by simpa using this.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (hL.filter _)]

/-- Numbers of minimal non-trivial and of maximal proper subgroups, read off the masks. -/
theorem counts {G : Type*} [Group G] {L : List ℕ} (f : Subgroup G ≃o Msk L) (b t : ℕ)
    (hb : (f ⊥).1 = b) (ht : (f ⊤).1 = t) (hL : L.Nodup) :
    Nat.card {H : Subgroup G // IsAtom H} =
      (L.filter (fun m => decide (m ≠ b ∧ ∀ k ∈ L, k &&& m = k → k ≠ m → k = b))).length ∧
    Nat.card {H : Subgroup G // IsCoatom H} =
      (L.filter (fun m => decide (m ≠ t ∧ ∀ k ∈ L, m &&& k = m → m ≠ k → k = t))).length := by
  have inj : ∀ H K : Subgroup G, H = K ↔ (f H).1 = (f K).1 := fun H K =>
    ⟨fun h => h ▸ rfl, fun h => f.injective (Subtype.ext h)⟩
  have le : ∀ H K : Subgroup G, H ≤ K ↔ (f H).1 &&& (f K).1 = (f H).1 := fun H K =>
    (f.le_iff_le (x := H) (y := K)).symm
  have sur : ∀ k ∈ L, ∃ K, (f K).1 = k := fun k hk =>
    ⟨f.symm (show Msk L from ⟨k, hk⟩), congrArg Subtype.val (f.apply_symm_apply _)⟩
  constructor
  · rw [← card_msk L hL (fun m => m ≠ b ∧ ∀ k ∈ L, k &&& m = k → k ≠ m → k = b)]
    refine Nat.card_congr (f.toEquiv.subtypeEquiv fun H => ?_)
    show IsAtom H ↔ (f H).1 ≠ b ∧ ∀ k ∈ L, k &&& (f H).1 = k → k ≠ (f H).1 → k = b
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun c => h1 ((inj _ _).mpr (c.trans hb.symm)), fun k hk l ne => ?_⟩
      obtain ⟨K, rfl⟩ := sur k hk
      have : K < H := lt_of_le_of_ne ((le _ _).mpr l) (fun c => ne (by rw [c]))
      rw [h2 K this, hb]
    · rintro ⟨h1, h2⟩
      refine ⟨fun c => h1 (c ▸ hb), fun K hK => ?_⟩
      apply (inj _ _).mpr
      rw [hb]
      exact h2 _ (f K).2 ((le _ _).mp hK.le) (fun c => hK.ne ((inj _ _).mpr c))
  · rw [← card_msk L hL (fun m => m ≠ t ∧ ∀ k ∈ L, m &&& k = m → m ≠ k → k = t)]
    refine Nat.card_congr (f.toEquiv.subtypeEquiv fun H => ?_)
    show IsCoatom H ↔ (f H).1 ≠ t ∧ ∀ k ∈ L, (f H).1 &&& k = (f H).1 → (f H).1 ≠ k → k = t
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun c => h1 ((inj _ _).mpr (c.trans ht.symm)), fun k hk l ne => ?_⟩
      obtain ⟨K, rfl⟩ := sur k hk
      have : H < K := lt_of_le_of_ne ((le _ _).mpr l) (fun c => ne (by rw [c]))
      rw [h2 K this, ht]
    · rintro ⟨h1, h2⟩
      refine ⟨fun c => h1 (c ▸ ht), fun K hK => ?_⟩
      apply (inj _ _).mpr
      rw [ht]
      exact h2 _ (f K).2 ((le _ _).mp hK.le) (fun c => hK.ne ((inj _ _).mpr c))

theorem not_dual {G : Type*} [Group G]
    (h : Nat.card {H : Subgroup G // IsAtom H} ≠ Nat.card {H : Subgroup G // IsCoatom H}) :
    ¬ Nonempty (Subgroup G ≃o (Subgroup G)ᵒᵈ) := by
  rintro ⟨e⟩
  apply h
  refine Nat.card_congr ((e.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun H => ?_)
  show IsAtom H ↔ IsCoatom (OrderDual.ofDual (e H))
  rw [← e.isAtom_iff H, ← isCoatom_dual_iff_isAtom]
  rfl

def eC : Fin 12 → Multiplicative (ZMod 12) :=
  ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3, Multiplicative.ofAdd 4, Multiplicative.ofAdd 5, Multiplicative.ofAdd 6, Multiplicative.ofAdd 7, Multiplicative.ofAdd 8, Multiplicative.ofAdd 9, Multiplicative.ofAdd 10, Multiplicative.ofAdd 11]
def tC : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1], [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2], [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]
def lC : List ℕ := [1, 65, 273, 585, 1365, 4095]
-- atoms 2 coatoms 2 [1, 2, 3, 4, 6, 12]
-- dual [(1, 4095), (65, 1365), (273, 585), (585, 273), (1365, 65), (4095, 1)]
def eV : Fin 4 → Multiplicative (ZMod 2 × ZMod 2) :=
  ![Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 1)]
def tV : List (List ℕ) :=
  [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
def lV : List ℕ := [1, 3, 5, 9, 15]
-- atoms 3 coatoms 3 [1, 2, 2, 2, 4]
-- dual [(1, 15), (3, 3), (5, 5), (9, 9), (15, 1)]
def eS : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2]
def tS : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [1, 0, 4, 5, 2, 3], [2, 5, 0, 4, 3, 1], [3, 4, 5, 0, 1, 2], [4, 3, 1, 2, 5, 0], [5, 2, 3, 1, 0, 4]]
def lS : List ℕ := [1, 3, 5, 9, 49, 63]
-- atoms 4 coatoms 4 [1, 2, 2, 2, 3, 6]
-- dual [(1, 63), (3, 3), (5, 5), (9, 9), (49, 49), (63, 1)]
def eA : Fin 12 → alternatingGroup (Fin 4) :=
  ![⟨1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 0 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 2 * Equiv.swap 0 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 1 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]
def tA : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 3, 9, 0, 10, 11, 2, 4, 5, 6, 7, 8], [2, 7, 4, 11, 0, 10, 5, 8, 1, 3, 6, 9], [3, 0, 6, 1, 7, 8, 9, 10, 11, 2, 4, 5], [4, 8, 0, 9, 2, 6, 10, 1, 7, 11, 5, 3], [5, 6, 8, 10, 11, 0, 1, 9, 2, 7, 3, 4], [6, 10, 7, 5, 3, 4, 8, 11, 0, 1, 9, 2], [7, 11, 3, 2, 6, 9, 4, 0, 10, 5, 8, 1], [8, 9, 11, 4, 5, 3, 0, 2, 6, 10, 1, 7], [9, 4, 10, 8, 1, 7, 11, 5, 3, 0, 2, 6], [10, 5, 1, 6, 9, 2, 7, 3, 4, 8, 11, 0], [11, 2, 5, 7, 8, 1, 3, 6, 9, 4, 0, 10]]
def lA : List ℕ := [1, 11, 21, 33, 129, 321, 513, 673, 3073, 4095]
-- atoms 7 coatoms 5 [1, 3, 3, 2, 2, 3, 2, 4, 3, 12]
def eD : Fin 8 → DihedralGroup 4 :=
  ![.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3]
def tD : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 4, 5, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 5, 6, 7, 4], [4, 5, 6, 7, 0, 1, 2, 3], [5, 6, 7, 4, 3, 0, 1, 2], [6, 7, 4, 5, 2, 3, 0, 1], [7, 4, 5, 6, 1, 2, 3, 0]]
def lD : List ℕ := [1, 5, 15, 17, 33, 65, 85, 129, 165, 255]
-- atoms 5 coatoms 3 [1, 2, 4, 2, 2, 2, 4, 2, 4, 8]
def eQ : Fin 8 → QuaternionGroup 2 :=
  ![.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3]
def tQ : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 4, 5, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 5, 6, 7, 4], [4, 5, 6, 7, 2, 3, 0, 1], [5, 6, 7, 4, 1, 2, 3, 0], [6, 7, 4, 5, 0, 1, 2, 3], [7, 4, 5, 6, 3, 0, 1, 2]]
def lQ : List ℕ := [1, 5, 15, 85, 165, 255]
-- atoms 1 coatoms 3 [1, 2, 4, 4, 4, 8]

theorem isoC : ∃ f : Subgroup (Multiplicative (ZMod 12)) ≃o Msk lC, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ 12 - 1 :=
  subgroup_iso _ 12 eC (by decide) (by decide) (by decide) tC (by decide) lC (by decide +kernel)

theorem isoV : ∃ f : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) ≃o Msk lV, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ 4 - 1 :=
  subgroup_iso _ 4 eV (by decide) (by decide) (by decide) tV (by decide) lV (by decide +kernel)

theorem isoS : ∃ f : Subgroup (Equiv.Perm (Fin 3)) ≃o Msk lS, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ 6 - 1 :=
  subgroup_iso _ 6 eS (by decide) (by decide) (by decide) tS (by decide) lS (by decide +kernel)

theorem isoA : ∃ f : Subgroup (alternatingGroup (Fin 4)) ≃o Msk lA, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ 12 - 1 :=
  subgroup_iso _ 12 eA (by decide) (by decide) (by decide) tA (by decide) lA (by decide +kernel)

theorem isoD : ∃ f : Subgroup (DihedralGroup 4) ≃o Msk lD, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ 8 - 1 :=
  subgroup_iso _ 8 eD (by decide) (by decide) (by decide) tD (by decide) lD (by decide +kernel)

theorem isoQ : ∃ f : Subgroup (QuaternionGroup 2) ≃o Msk lQ, (f ⊥).1 = 1 ∧ (f ⊤).1 = 2 ^ 8 - 1 :=
  subgroup_iso _ 8 eQ (by decide) (by decide) (by decide) tQ (by decide) lQ (by decide +kernel)

theorem dualC : Nonempty (Subgroup (Multiplicative (ZMod 12)) ≃o (Subgroup (Multiplicative (ZMod 12)))ᵒᵈ) := by
  obtain ⟨f, _⟩ := isoC
  exact dual_of f (fun a => if a = 1 then 4095 else if a = 65 then 1365 else if a = 273 then 585 else if a = 585 then 273 else if a = 1365 then 65 else if a = 4095 then 1 else 0) (by unfold lC; decide +kernel)

theorem dualV : Nonempty (Subgroup (Multiplicative (ZMod 2 × ZMod 2)) ≃o (Subgroup (Multiplicative (ZMod 2 × ZMod 2)))ᵒᵈ) := by
  obtain ⟨f, _⟩ := isoV
  exact dual_of f (fun a => if a = 1 then 15 else if a = 3 then 3 else if a = 5 then 5 else if a = 9 then 9 else if a = 15 then 1 else 0) (by unfold lV; decide +kernel)

theorem dualS : Nonempty (Subgroup (Equiv.Perm (Fin 3)) ≃o (Subgroup (Equiv.Perm (Fin 3)))ᵒᵈ) := by
  obtain ⟨f, _⟩ := isoS
  exact dual_of f (fun a => if a = 1 then 63 else if a = 3 then 3 else if a = 5 then 5 else if a = 9 then 9 else if a = 49 then 49 else if a = 63 then 1 else 0) (by unfold lS; decide +kernel)

theorem countA : Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // IsAtom H} = 7 ∧
    Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // IsCoatom H} = 5 := by
  obtain ⟨f, hb, ht⟩ := isoA
  obtain ⟨a, c⟩ := counts f _ _ hb ht (by unfold lA; decide)
  rw [a, c]
  unfold lA
  decide +kernel

theorem countD : Nat.card {H : Subgroup (DihedralGroup 4) // IsAtom H} = 5 ∧
    Nat.card {H : Subgroup (DihedralGroup 4) // IsCoatom H} = 3 := by
  obtain ⟨f, hb, ht⟩ := isoD
  obtain ⟨a, c⟩ := counts f _ _ hb ht (by unfold lD; decide)
  rw [a, c]
  unfold lD
  decide +kernel

theorem countQ : Nat.card {H : Subgroup (QuaternionGroup 2) // IsAtom H} = 1 ∧
    Nat.card {H : Subgroup (QuaternionGroup 2) // IsCoatom H} = 3 := by
  obtain ⟨f, hb, ht⟩ := isoQ
  obtain ⟨a, c⟩ := counts f _ _ hb ht (by unfold lQ; decide)
  rw [a, c]
  unfold lQ
  decide +kernel

/-- Three elements, `0` below the two others. -/
def Vee := Fin 3

instance : PartialOrder Vee where
  le a b := a = b ∨ a = (0 : Fin 3)
  le_refl _ := Or.inl rfl
  le_trans a b c h k := by
    rcases h with rfl | h
    · exact k
    · exact Or.inr h
  le_antisymm a b h k := by
    rcases h with h | h
    · exact h
    · rcases k with k | k
      · exact k.symm
      · exact h.trans k.symm

/-- Two comparable elements `0 < 1` and a point `2`. -/
def PairPoint := Fin 3

instance : PartialOrder PairPoint where
  le a b := a = b ∨ (a = (0 : Fin 3) ∧ b = (1 : Fin 3))
  le_refl _ := Or.inl rfl
  le_trans a b c h k := by
    rcases h with rfl | ⟨h, h'⟩
    · exact k
    · rcases k with rfl | ⟨k, _⟩
      · exact Or.inr ⟨h, h'⟩
      · exact absurd (show (1 : Fin 3) = 0 from h'.symm.trans k) (by decide)
  le_antisymm a b h k := by
    rcases h with h | ⟨h, h'⟩
    · exact h
    · rcases k with k | ⟨k, _⟩
      · exact k.symm
      · exact absurd (show (1 : Fin 3) = 0 from h'.symm.trans k) (by decide)

theorem small_self_dual (P : Type u) [PartialOrder P] [Finite P] (h : Nat.card P < 3) :
    Nonempty (P ≃o Pᵒᵈ) := by
  classical
  by_cases c : ∃ a b : P, a < b
  · obtain ⟨a, b, hab⟩ := c
    have all : ∀ x : P, x = a ∨ x = b := by
      intro x
      by_contra n
      rw [not_or] at n
      have : Fintype P := Fintype.ofFinite P
      have h3 : ({x, a, b} : Finset P).card = 3 :=
        Finset.card_eq_three.mpr ⟨x, a, b, n.1, n.2, hab.ne, rfl⟩
      have := Finset.card_le_univ ({x, a, b} : Finset P)
      rw [Nat.card_eq_fintype_card] at h
      omega
    refine ⟨{ toEquiv := (Equiv.swap a b).trans OrderDual.toDual, map_rel_iff' := ?_ }⟩
    intro x y
    show Equiv.swap a b y ≤ Equiv.swap a b x ↔ x ≤ y
    have nba : ¬ b ≤ a := fun l => lt_irrefl _ (hab.trans_le l)
    rcases all x with rfl | rfl <;> rcases all y with rfl | rfl <;>
      simp [hab.le, nba]
  · have d : ∀ x y : P, x ≤ y → x = y := fun x y l => by
      by_contra n
      exact c ⟨x, y, lt_of_le_of_ne l n⟩
    refine ⟨{ toEquiv := OrderDual.toDual, map_rel_iff' := ?_ }⟩
    intro x y
    show y ≤ x ↔ x ≤ y
    exact ⟨fun l => (d _ _ l) ▸ le_rfl, fun l => (d _ _ l) ▸ le_rfl⟩

/-- x.grp.order.poset.14.solution -/
theorem poset_fourteen :
    (∀ (P : Type u) [PartialOrder P] [Finite P], Nat.card P < 3 → Nonempty (P ≃o Pᵒᵈ)) ∧
    (Nat.card Vee = 3 ∧ (∃ m : Vee, ∀ x, m ≤ x) ∧ (¬ ∃ m : Veeᵒᵈ, ∀ x, m ≤ x) ∧
      ¬ Nonempty (Vee ≃o Veeᵒᵈ)) ∧
    (∀ (P : Type u) [PartialOrder P], (∀ a b : P, a ≤ b → a = b) → Nonempty (P ≃o Pᵒᵈ)) ∧
    Nonempty (PairPoint ≃o PairPointᵒᵈ) ∧ Nonempty (Fin 3 ≃o (Fin 3)ᵒᵈ) ∧
    (∀ n : ℕ, 0 < n → ∃ e : {d : ℕ // d ∣ n} ≃ {d : ℕ // d ∣ n},
      (∀ d, (e d).1 = n / d.1) ∧ (∀ d, e (e d) = d) ∧
      ∀ a b, a.1 ∣ b.1 ↔ (e b).1 ∣ (e a).1) ∧
    (∀ (X : Type u) [Finite X], ∃ e : Set X ≃o (Set X)ᵒᵈ, ∀ A, OrderDual.ofDual (e A) = Aᶜ) ∧
    Nonempty (Subgroup (Multiplicative (ZMod 12)) ≃o (Subgroup (Multiplicative (ZMod 12)))ᵒᵈ) ∧
    Nonempty (Subgroup (Multiplicative (ZMod 2 × ZMod 2)) ≃o
      (Subgroup (Multiplicative (ZMod 2 × ZMod 2)))ᵒᵈ) ∧
    Nonempty (Subgroup (Equiv.Perm (Fin 3)) ≃o (Subgroup (Equiv.Perm (Fin 3)))ᵒᵈ) ∧
    (¬ Nonempty (Subgroup (DihedralGroup 4) ≃o (Subgroup (DihedralGroup 4))ᵒᵈ) ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // IsAtom H} = 5 ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // IsCoatom H} = 3) ∧
    (¬ Nonempty (Subgroup (QuaternionGroup 2) ≃o (Subgroup (QuaternionGroup 2))ᵒᵈ) ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // IsAtom H} = 1 ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // IsCoatom H} = 3) ∧
    (¬ Nonempty (Subgroup (alternatingGroup (Fin 4)) ≃o
        (Subgroup (alternatingGroup (Fin 4)))ᵒᵈ) ∧
      Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // IsAtom H} = 7 ∧
      Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // IsCoatom H} = 5) := by
  have vee : ¬ Nonempty (Vee ≃o Veeᵒᵈ) := by
    rintro ⟨e⟩
    have bot : ∀ x : Vee, (show Vee from (0 : Fin 3)) ≤ x := fun x => Or.inr rfl
    have top : ∀ y : Vee, y ≤ OrderDual.ofDual (e (show Vee from (0 : Fin 3))) := by
      intro y
      have := e.monotone (bot (e.symm (OrderDual.toDual y)))
      rw [e.apply_symm_apply] at this
      exact this
    have no : ∀ m : Vee, ¬ ∀ y : Vee, y ≤ m := by
      intro m h
      have h1 : (1 : Fin 3) = m ∨ (1 : Fin 3) = 0 := h (1 : Fin 3)
      have h2 : (2 : Fin 3) = m ∨ (2 : Fin 3) = 0 := h (2 : Fin 3)
      have a : (1 : Fin 3) = m := h1.resolve_right (by decide)
      have b : (2 : Fin 3) = m := h2.resolve_right (by decide)
      exact absurd (a.trans b.symm) (by decide)
    exact no _ top
  refine ⟨small_self_dual, ⟨?_, ?_, ?_, vee⟩, ?_, ?_, ⟨Fin.revOrderIso.symm⟩, ?_, ?_,
    dualC, dualV, dualS, ?_, ?_, ?_⟩
  · show Nat.card (Fin 3) = 3
    simp
  · exact ⟨(0 : Fin 3), fun x => Or.inr rfl⟩
  · rintro ⟨m, h⟩
    have h1 : (1 : Fin 3) = OrderDual.ofDual m ∨ (1 : Fin 3) = 0 :=
      h (OrderDual.toDual (show Vee from (1 : Fin 3)))
    have h2 : (2 : Fin 3) = OrderDual.ofDual m ∨ (2 : Fin 3) = 0 :=
      h (OrderDual.toDual (show Vee from (2 : Fin 3)))
    have a := h1.resolve_right (by decide)
    have b := h2.resolve_right (by decide)
    exact absurd (a.trans b.symm) (by decide)
  · intro P _ d
    refine ⟨{ toEquiv := OrderDual.toDual, map_rel_iff' := ?_ }⟩
    intro x y
    show y ≤ x ↔ x ≤ y
    exact ⟨fun l => (d _ _ l) ▸ le_rfl, fun l => (d _ _ l) ▸ le_rfl⟩
  · refine ⟨{ toEquiv := (Equiv.swap (0 : Fin 3) 1).trans OrderDual.toDual, map_rel_iff' := ?_ }⟩
    intro x y
    revert x y
    show ∀ x y : Fin 3, (Equiv.swap (0 : Fin 3) 1 y = Equiv.swap 0 1 x ∨
      Equiv.swap (0 : Fin 3) 1 y = 0 ∧ Equiv.swap (0 : Fin 3) 1 x = 1) ↔
      (x = y ∨ x = 0 ∧ y = 1)
    decide
  · intro n hn
    let e : {d : ℕ // d ∣ n} → {d : ℕ // d ∣ n} := fun d => ⟨n / d.1, Nat.div_dvd_of_dvd d.2⟩
    have inv : Function.Involutive e := fun d =>
      Subtype.ext (Nat.div_div_self d.2 hn.ne')
    have mono : ∀ a b : {d : ℕ // d ∣ n}, a.1 ∣ b.1 → (e b).1 ∣ (e a).1 := by
      intro a b h
      exact Nat.div_dvd_div_left b.2 h
    refine ⟨inv.toPerm e, fun d => rfl, inv, fun a b => ⟨mono a b, fun h => ?_⟩⟩
    have := mono (e b) (e a) h
    rwa [inv a, inv b] at this
  · intro X _
    exact ⟨OrderIso.compl (Set X), fun A => rfl⟩
  · exact ⟨not_dual (by rw [countD.1, countD.2]; decide), countD⟩
  · exact ⟨not_dual (by rw [countQ.1, countQ.2]; decide), countQ⟩
  · exact ⟨not_dual (by rw [countA.1, countA.2]; decide), countA⟩

end Arche.Lessons.Sol.L2.B28
