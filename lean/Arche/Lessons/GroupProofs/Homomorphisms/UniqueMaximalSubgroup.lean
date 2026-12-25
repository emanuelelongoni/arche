import Arche.Lessons.GroupProofs.Homomorphisms.SimpleAbelianGroups
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# A group with exactly one maximal subgroup

The only maximal subgroup is fixed by every automorphism, the quotient by it has prime order, and a
finitely generated group of this kind is cyclic of prime power order.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.UniqueMaximalSubgroup

open Subgroup

variable {G : Type*} [Group G]

/-- A subgroup `M ≠ G` with no subgroup strictly between `M` and `G`. -/
def IsMaximal (M : Subgroup G) : Prop := M ≠ ⊤ ∧ ¬ ∃ L : Subgroup G, M < L ∧ L < ⊤

/-- `M` is the only maximal subgroup of `G`. -/
def IsOnlyMaximal (M : Subgroup G) : Prop := IsMaximal M ∧ ∀ L : Subgroup G, IsMaximal L → L = M

theorem IsMaximal.eq_or_eq_top {M L : Subgroup G} (hM : IsMaximal M) (le : M ≤ L) :
    L = M ∨ L = ⊤ := by
  by_contra h
  rw [not_or] at h
  exact hM.2 ⟨L, lt_of_le_of_ne le (Ne.symm h.1), Ne.lt_top h.2⟩

/-- The cited fact on prime index, from the tower law. -/
theorem isMaximal_of_prime_index {M : Subgroup G} (prime : M.index.Prime) : IsMaximal M := by
  refine ⟨fun top => prime.one_lt.ne (by rw [top, index_top]), ?_⟩
  rintro ⟨L, above, below⟩
  have tower : M.relIndex L * L.index = M.index := relIndex_mul_index above.le
  rcases Nat.prime_mul_iff.mp (tower.symm ▸ prime) with ⟨_, one⟩ | ⟨_, one⟩
  · exact below.ne (index_eq_one.mp one)
  · exact above.not_ge (relIndex_eq_one.mp one)

/-- The cited existence theorem: in a finitely generated group every proper subgroup lies in a maximal
subgroup. By Zorn's lemma: a union of a chain of proper subgroups is proper, since otherwise one member
would contain a finite generating set. -/
theorem exists_maximal_above [Group.FG G] {H : Subgroup G} (proper : H ≠ ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ IsMaximal M := by
  obtain ⟨-, S, -, hS⟩ := Group.fg_iff'.mp ‹Group.FG G›
  obtain ⟨M, le, hM⟩ := zorn_le_nonempty₀ {K : Subgroup G | K ≠ ⊤} (by
    intro c hc chain K₀ hK₀
    refine ⟨sSup c, fun top => ?_, fun K hK => le_sSup hK⟩
    have collect : ∀ T : Finset G, ∃ K ∈ c, ∀ t ∈ T, t ∈ K := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => exact ⟨K₀, hK₀, by simp⟩
      | insert t T _ ih =>
        obtain ⟨K, hK, sub⟩ := ih
        have mem : t ∈ sSup c := top ▸ mem_top t
        obtain ⟨L, hL, ht⟩ := (mem_sSup_of_directedOn ⟨K₀, hK₀⟩ chain.directedOn).mp mem
        rcases chain.total hK hL with h | h
        · refine ⟨L, hL, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ht
          · exact h (sub x hx)
        · refine ⟨K, hK, fun x hx => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h ht
          · exact sub x hx
    obtain ⟨K, hK, sub⟩ := collect S
    refine hc hK (top_le_iff.mp ?_)
    rw [← hS, closure_le]
    exact fun x hx => sub x hx) H proper
  refine ⟨M, le, hM.prop, ?_⟩
  rintro ⟨L, above, below⟩
  exact above.not_ge (hM.le_of_ge below.ne above.le)

/-- Part 1: an automorphism carries maximal subgroups to maximal subgroups. -/
theorem fixed_by_automorphisms {M : Subgroup G} (only : IsOnlyMaximal M) (f : G ≃* G) :
    M.map f.toMonoidHom = M := by
  have back : ∀ L : Subgroup G, (L.comap f.toMonoidHom).map f.toMonoidHom = L := fun L =>
    map_comap_eq_self_of_surjective f.surjective L
  refine only.2 _ ⟨fun top => only.1.1 ?_, ?_⟩
  · rw [← comap_map_eq_self_of_injective (f := f.toMonoidHom) f.injective M, top, comap_top]
  · rintro ⟨L, above, below⟩
    rcases only.1.eq_or_eq_top (map_le_iff_le_comap.mp above.le) with e | e
    · exact above.ne (by rw [← back L, e])
    · exact below.ne (by rw [← back L, e, map_top_of_surjective _ f.surjective])

theorem normal_of_onlyMaximal {M : Subgroup G} (only : IsOnlyMaximal M) : M.Normal := by
  refine ⟨fun x hx g => ?_⟩
  have := fixed_by_automorphisms only (MulAut.conj g)
  rw [← this]
  exact ⟨x, hx, rfl⟩

/-- Part 2: the quotient has exactly two subgroups, so it is cyclic of prime order. -/
theorem quotient_prime {M : Subgroup G} [M.Normal] (maximal : IsMaximal M) :
    IsCyclic (G ⧸ M) ∧ (Nat.card (G ⧸ M)).Prime := by
  have surj : Function.Surjective (QuotientGroup.mk' M) := QuotientGroup.mk'_surjective M
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr maximal.1
  refine SimpleAbelianGroups.cyclic_of_prime_order fun K => ?_
  have above : M ≤ K.comap (QuotientGroup.mk' M) := fun x hx => by
    have : QuotientGroup.mk' M x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [mem_comap, this]
    exact K.one_mem
  rcases maximal.eq_or_eq_top above with e | e
  · left
    rw [← map_comap_eq_self_of_surjective surj K, e, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  · right
    rw [← map_comap_eq_self_of_surjective surj K, e, map_top_of_surjective _ surj]

/-- An infinite cyclic group has two maximal subgroups, of index `2` and `3`. -/
theorem finite_of_onlyMaximal [IsCyclic G] {M : Subgroup G} (only : IsOnlyMaximal M) :
    Finite G := by
  by_contra infinite
  rw [not_finite_iff_infinite] at infinite
  let e : G ≃* Multiplicative ℤ := intCyclicMulEquiv.symm
  let K : ℤ → Subgroup G := fun q => (AddSubgroup.zmultiples q).toSubgroup.comap e.toMonoidHom
  have index : ∀ q : ℤ, (K q).index = q.natAbs := fun q => by
    rw [index_comap_of_surjective _ e.surjective]
    exact Int.index_zmultiples q
  have two := only.2 (K 2) (isMaximal_of_prime_index (by rw [index]; norm_num))
  have three := only.2 (K 3) (isMaximal_of_prime_index (by rw [index]; norm_num))
  have h2 := index 2
  have h3 := index 3
  rw [two] at h2
  rw [three, h2] at h3
  norm_num at h3

/-- Part 3: an element outside `M` lies in no maximal subgroup, so it generates `G`; and two primes
dividing `|G|` would give two maximal subgroups. -/
theorem cyclic_of_prime_power_order [Group.FG G] {M : Subgroup G} (only : IsOnlyMaximal M) :
    IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ Nat.card G = p ^ k ∧ Nat.card M = p ^ (k - 1) ∧
      ∀ L : Subgroup G, Nat.card L = p ^ (k - 1) → L = M := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
    by_contra h
    push Not at h
    exact only.1.1 ((eq_top_iff' M).mpr h)
  have top : zpowers g = ⊤ := by
    by_contra proper
    obtain ⟨L, le, hL⟩ := exists_maximal_above proper
    exact hg (only.2 L hL ▸ le (mem_zpowers g))
  have cyclic : IsCyclic G := ⟨g, (eq_top_iff' _).mp top⟩
  have : Finite G := finite_of_onlyMaximal only
  have card : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, top, card_top]
  have pos : 0 < Nat.card G := Nat.card_pos
  -- For each prime `q` dividing `|G|`, `M` is the subgroup generated by `g ^ q`.
  have size : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → Nat.card M * q = Nat.card G := by
    intro q hq dvd
    have order : Nat.card (zpowers (g ^ q)) = Nat.card G / q := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hq.ne_zero (card ▸ dvd), card]
    have mul : Nat.card (zpowers (g ^ q)) * q = Nat.card G := by
      rw [order, Nat.div_mul_cancel dvd]
    have index : (zpowers (g ^ q)).index = q := by
      have := card_mul_index (zpowers (g ^ q))
      rw [← mul] at this
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos this
    rw [← only.2 _ (isMaximal_of_prime_index (index.symm ▸ hq))]
    exact mul
  have ne_one : Nat.card G ≠ 1 := fun one => by
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    exact only.1.1 (Subsingleton.elim _ _)
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd ne_one
  have unique : ∀ {q : ℕ}, q.Prime → q ∣ Nat.card G → q = p := fun {q} hq h =>
    Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := M)) ((size q hq h).trans (size p hp dvd).symm)
  obtain ⟨k, hk⟩ : ∃ k, Nat.card G = p ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd pos.ne' unique⟩
  have k_pos : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    exact ne_one (by rw [hk, this, pow_zero])
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have sizeM : Nat.card M = p ^ j := by
    have := size p hp dvd
    rw [hk, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this
  refine ⟨cyclic, p, j + 1, hp, k_pos, hk, sizeM, fun L hL => only.2 L ?_⟩
  have index := card_mul_index L
  rw [hL, hk, Nat.add_sub_cancel, pow_succ] at index
  exact isMaximal_of_prime_index (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) index ▸ hp)

/-- The converse: in a cyclic group `⟨c⟩` of order `p ^ k` every proper subgroup lies in `⟨c ^ p⟩`. -/
theorem onlyMaximal_of_cyclic [IsCyclic G] {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (card : Nat.card G = p ^ k) : ∃ M : Subgroup G, IsOnlyMaximal M := by
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ (pow_pos hp.pos k).ne')
  obtain ⟨c, hc⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  have order : orderOf c = p ^ k := by rw [← Nat.card_zpowers, hc, card_top, card]
  have size : ∀ i ≤ k, Nat.card (zpowers (c ^ p ^ i)) = p ^ (k - i) := by
    intro i hi
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (pow_pos hp.pos i).ne' (order ▸ pow_dvd_pow p hi),
      order, Nat.pow_div hi hp.pos]
  have proper : zpowers (c ^ p) ≠ ⊤ := fun top => by
    have := size 1 hk
    rw [pow_one, top, card_top, card] at this
    have := Nat.pow_right_injective hp.two_le this
    omega
  have below : ∀ L : Subgroup G, L ≠ ⊤ → L ≤ zpowers (c ^ p) := by
    intro L hL
    obtain ⟨j, hj, cardL⟩ := (Nat.dvd_prime_pow hp).mp (card ▸ card_subgroup_dvd_card L)
    have lt : j < k := lt_of_le_of_ne hj fun e =>
      hL (eq_top_of_card_eq L (by rw [cardL, card, e]))
    have eq : L = zpowers (c ^ p ^ (k - j)) :=
      IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [cardL, size _ (Nat.sub_le k j)]; congr 1; omega)
    rw [eq, zpowers_le]
    refine mem_zpowers_iff.mpr ⟨(p ^ (k - j - 1) : ℕ), ?_⟩
    rw [zpow_natCast, ← pow_mul, ← pow_succ']
    congr 2
    omega
  refine ⟨zpowers (c ^ p), ⟨proper, ?_⟩, fun L hL => ?_⟩
  · rintro ⟨L, above, lt⟩
    exact above.not_ge (below L lt.ne)
  · rcases hL.eq_or_eq_top (below L hL.1) with e | e
    · exact e.symm
    · exact absurd e proper

/-- `grp.homs.unique-maximal-subgroup.proof-normal-then-correspondence`: the only maximal subgroup is
fixed by automorphisms, so normal; the correspondence theorem leaves two subgroups in the quotient;
and in a finitely generated group an element outside `M` generates. -/
theorem unique_maximal_subgroup :
    (∀ M : Subgroup G, IsOnlyMaximal M →
      (∀ f : G ≃* G, M.map f.toMonoidHom = M) ∧
      (∃ _ : M.Normal, IsCyclic (G ⧸ M) ∧ (Nat.card (G ⧸ M)).Prime) ∧
      (Finite G ∨ Group.FG G →
        IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ Nat.card G = p ^ k ∧ Nat.card M = p ^ (k - 1) ∧
          ∀ L : Subgroup G, Nat.card L = p ^ (k - 1) → L = M)) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → IsCyclic G → Nat.card G = p ^ k →
      ∃! M : Subgroup G, IsMaximal M) := by
  refine ⟨fun M only => ⟨fixed_by_automorphisms only, ⟨normal_of_onlyMaximal only, ?_⟩, ?_⟩, ?_⟩
  · have := normal_of_onlyMaximal only
    exact quotient_prime only.1
  · rintro (finite | fg)
    · exact cyclic_of_prime_power_order only
    · exact cyclic_of_prime_power_order only
  · intro p k hp hk _ card
    obtain ⟨M, only⟩ := onlyMaximal_of_cyclic hp hk card
    exact ⟨M, only⟩

end Arche.Lessons.GroupProofs.Homomorphisms.UniqueMaximalSubgroup
