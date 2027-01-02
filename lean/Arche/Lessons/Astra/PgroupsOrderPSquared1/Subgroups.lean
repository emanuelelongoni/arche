import Mathlib

namespace Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups
open Subgroup Finset
variable {G : Type*} [Group G] {p : ℕ}

abbrev Elements (G : Type*) [Group G] (p : ℕ) := {x : G // orderOf x = p}
abbrev Subs (G : Type*) [Group G] (p : ℕ) := {H : Subgroup G // Nat.card H = p}
abbrev C (n : ℕ) := Multiplicative (ZMod n)

lemma others {A : Type*} [Finite A] (a : A) :
    Nat.card {x : A // x ≠ a} = Nat.card A - 1 := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· = a),
    Fintype.card_subtype_eq]

variable [Finite G]

lemma generator (hp : p.Prime) {H : Subgroup G} (hH : Nat.card H = p)
    {x : G} (hx : x ∈ H) (hne : x ≠ 1) : orderOf x = p ∧ zpowers x = H := by
  have le : zpowers x ≤ H := zpowers_le.mpr hx
  have dvd := card_dvd_of_le le
  rw [Nat.card_zpowers,hH] at dvd
  have ho := ((Nat.dvd_prime hp).mp dvd).resolve_left (mt orderOf_eq_one_iff.mp hne)
  exact ⟨ho,eq_of_le_of_card_ge le (by rw [Nat.card_zpowers,hH,ho])⟩

/-- Count by partitioning the elements of order p according to their generated subgroup. -/
lemma blocks (G : Type*) [Group G] [Finite G] (hp : p.Prime) :
    Nat.card (Elements G p) = Nat.card (Subs G p) * (p-1) := by
  classical
  let := Fintype.ofFinite (Subs G p)
  let Block (H : Subs G p) := {x : H.val // x ≠ 1}
  let forget : (Σ H, Block H) → Elements G p := fun ⟨H,x⟩ =>
    ⟨x.val.val, (generator hp H.property x.val.property (fun e => x.property (Subtype.ext e))).1⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨H,x⟩ ⟨K,y⟩ he
      have eq : x.val.val = y.val.val := congrArg Subtype.val he
      have hx := (generator hp H.property x.val.property (fun e => x.property (Subtype.ext e))).2
      have hy := (generator hp K.property y.val.property (fun e => y.property (Subtype.ext e))).2
      have eq' : H = K := Subtype.ext (hx.symm.trans ((congrArg zpowers eq).trans hy))
      subst K
      exact congrArg (Sigma.mk H) (Subtype.ext (Subtype.ext eq))
    · rintro ⟨x,hx⟩
      have hne : x ≠ 1 := fun e => hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr e))
      refine ⟨⟨⟨zpowers x,(Nat.card_zpowers x).trans hx⟩,
        ⟨⟨x,mem_zpowers x⟩,fun e => hne (congrArg Subtype.val e)⟩⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective forget bij),Nat.card_sigma]
  have hc (H : Subs G p) : Nat.card (Block H) = p-1 := (others (1 : H.val)).trans (by rw [H.property])
  simp [hc,Nat.card_eq_fintype_card]

lemma total (hp : p.Prime) (hg : Nat.card G = p^2) :
    Nat.card (Subgroup G) = Nat.card (Subs G p) + 2 := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  have lt : p < p^2 := by nlinarith [hp.one_lt]
  have ne : (⊥ : Subgroup G) ≠ ⊤ := by
    intro he
    have := congrArg (fun H : Subgroup G => Nat.card H) he
    simp only [card_bot,card_top,hg] at this
    exact (hp.one_lt.trans lt).ne this
  have h : univ.filter (fun H : Subgroup G => Nat.card H ≠ p) = {⊥,⊤} := by
    ext H
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hn
      obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow hp).mp (hg ▸ H.card_subgroup_dvd_card)
      interval_cases k
      · exact Or.inl (Subgroup.card_eq_one.mp (by simpa using h))
      · exact False.elim (hn (by simpa using h))
      · exact Or.inr (eq_of_le_of_card_ge le_top (by rw [card_top,hg,h]))
    · rintro (rfl | rfl)
      · rw [card_bot]; exact hp.ne_one.symm
      · rw [card_top,hg]; exact lt.ne'
  have count := card_filter_add_card_filter_not (s := (univ : Finset (Subgroup G)))
    (fun H => Nat.card H = p)
  rw [h,card_pair ne,card_univ] at count
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact count.symm

lemma all_others (hp : p.Prime) (h : ∀ x : G, x ≠ 1 → orderOf x = p) :
    Nat.card (Elements G p) = Nat.card G - 1 := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight (fun x => ?_))).trans (others (1 : G))
  exact ⟨fun hx he => hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr he)),h x⟩

lemma single_forces_cyclic (hp : p.Prime) (hg : Nat.card G = p^2)
    (hu : Nat.card (Subs G p) = 1) : IsCyclic G := by
  by_contra hn
  have he : ∀ x : G, x ≠ 1 → orderOf x = p := by
    intro x hx
    obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow hp).mp (hg ▸ orderOf_dvd_natCard x)
    interval_cases k
    · exact False.elim (hx (orderOf_eq_one_iff.mp (by simpa using h)))
    · simpa using h
    · exact False.elim (hn (isCyclic_of_orderOf_eq_card x (h.trans hg.symm)))
  have count := blocks G hp
  rw [all_others hp he,hg,hu,one_mul] at count
  have lt : p < p^2 := by nlinarith [hp.one_lt]
  have back := congrArg (· + 1) count
  rw [Nat.sub_add_cancel (hp.one_lt.trans lt).le,Nat.sub_add_cancel hp.one_lt.le] at back
  exact lt.ne back.symm

theorem certificate (p : ℕ) (hp : p.Prime) :
    (Nat.card (Elements (C (p^2)) p) = p-1 ∧ Nat.card (Subs (C (p^2)) p) = 1 ∧
      Nat.card (Subgroup (C (p^2))) = 3) ∧
    (Nat.card (Elements (C p × C p) p) = p^2-1 ∧ Nat.card (Subs (C p × C p) p) = p+1 ∧
      Nat.card (Subgroup (C p × C p)) = p+3) ∧
    (∀ (A : Type*) [Group A], Nat.card A = p^2 → Nat.card (Subs A p) = 1 → IsCyclic A) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  refine ⟨?_,?_,?_⟩
  · have size : Nat.card (C (p^2)) = p^2 := Nat.card_zmod _
    have count : Nat.card (Elements (C (p^2)) p) = p-1 := by
      have dvd : p ∣ Fintype.card (C (p^2)) := by
        rw [← Nat.card_eq_fintype_card,size]
        exact dvd_pow_self p (by decide)
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype,
        IsCyclic.card_orderOf_eq_totient dvd,Nat.totient_prime hp]
    have hs : Nat.card (Subs (C (p^2)) p) = 1 := by
      apply mul_right_cancel₀ hpos.ne'
      rw [one_mul,← blocks _ hp,count]
    exact ⟨count,hs,by rw [total hp size,hs]⟩
  · have size : Nat.card (C p × C p) = p^2 := by
      rw [Nat.card_prod,show Nat.card (C p) = p from Nat.card_zmod p,sq]
    have killed (x : C p) : x ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow,toAdd_one,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have count : Nat.card (Elements (C p × C p) p) = p^2-1 := by
      rw [← size]
      apply all_others hp
      intro x hx
      have h : x ^ p = 1 := Prod.ext (killed x.1) (killed x.2)
      exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h)).resolve_left
        (mt orderOf_eq_one_iff.mp hx)
    have hs : Nat.card (Subs (C p × C p) p) = p+1 := by
      apply mul_right_cancel₀ hpos.ne'
      rw [← blocks _ hp,count]
      have h1 := hp.one_lt
      zify [h1.le,show 1 ≤ p^2 by nlinarith]
      ring
    exact ⟨count,hs,by rw [total hp size,hs]⟩
  · intro A _ hA h
    have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
    exact single_forces_cyclic hp hA h

end Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups
