import Mathlib
import Arche.Lessons.GroupSeries.JordanHolder

/-!
Certificates for worked solutions: the exercises 10 to 17 on the extension problem.
-/

namespace Arche.Lessons.Sol.L5.B11

open Subgroup

universe u v w w'

abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev V := C 2 × C 2

/-- `(G, ι, π)` is an extension of `N` by `Q`. -/
structure IsExt {N : Type*} {Q : Type*} {G : Type*} [Group N] [Group Q] [Group G]
    (ι : N →* G) (π : G →* Q) : Prop where
  inj : Function.Injective ι
  surj : Function.Surjective π
  exact : ι.range = π.ker

/-- Equivalence of extensions. -/
def Eqv {N Q G G' : Type*} [Group N] [Group Q] [Group G] [Group G']
    (ι : N →* G) (π : G →* Q) (ι' : N →* G') (π' : G' →* Q) : Prop :=
  ∃ θ : G ≃* G', (∀ n, θ (ι n) = ι' n) ∧ ∀ g, π' (θ g) = π g

section Basic

variable {N Q G G' G'' : Type*} [Group N] [Group Q] [Group G] [Group G'] [Group G'']
  {ι : N →* G} {π : G →* Q} {ι' : N →* G'} {π' : G' →* Q} {ι'' : N →* G''} {π'' : G'' →* Q}

lemma Eqv.symm (h : Eqv ι π ι' π') : Eqv ι' π' ι π := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨θ.symm, fun n => ?_, fun g => ?_⟩
  · rw [← h1, θ.symm_apply_apply]
  · rw [← h2, θ.apply_symm_apply]

lemma Eqv.trans (h : Eqv ι π ι' π') (k : Eqv ι' π' ι'' π'') : Eqv ι π ι'' π'' := by
  obtain ⟨θ, h1, h2⟩ := h
  obtain ⟨φ, k1, k2⟩ := k
  exact ⟨θ.trans φ, fun n => by simp [h1, k1], fun g => by simp [h2, k2]⟩

lemma proj_incl (E : IsExt ι π) (n : N) : π (ι n) = 1 := by
  rw [← MonoidHom.mem_ker, ← E.exact]; exact ⟨n, rfl⟩

lemma mem_of_proj (E : IsExt ι π) {g : G} (h : π g = 1) : ∃ n, ι n = g := by
  rw [← MonoidHom.mem_ker, ← E.exact] at h; exact h

lemma conj_mem_incl (E : IsExt ι π) (g : G) (n : N) : ∃ m, ι m = g * ι n * g⁻¹ :=
  mem_of_proj E (by rw [map_mul, map_mul, map_inv, proj_incl E, mul_one, mul_inv_cancel])

/-- A morphism of extensions is bijective. -/
lemma short_five (E : IsExt ι π) (E' : IsExt ι' π') (θ : G →* G')
    (h1 : ∀ n, θ (ι n) = ι' n) (h2 : ∀ g, π' (θ g) = π g) : Function.Bijective θ := by
  refine ⟨(injective_iff_map_eq_one θ).mpr fun g hg => ?_, fun g' => ?_⟩
  · obtain ⟨n, rfl⟩ := mem_of_proj E (g := g) (by rw [← h2, hg, map_one])
    rw [h1] at hg
    rw [E'.inj (hg.trans (map_one ι').symm), map_one]
  · obtain ⟨g, hg⟩ := E.surj (π' g')
    obtain ⟨n, hn⟩ := mem_of_proj E' (g := g' * (θ g)⁻¹)
      (by rw [map_mul, map_inv, h2, hg, mul_inv_cancel])
    exact ⟨ι n * g, by rw [map_mul, h1, hn, inv_mul_cancel_right]⟩

lemma eqv_of_hom (E : IsExt ι π) (E' : IsExt ι' π') (θ : G →* G')
    (h1 : ∀ n, θ (ι n) = ι' n) (h2 : ∀ g, π' (θ g) = π g) : Eqv ι π ι' π' :=
  ⟨MulEquiv.ofBijective θ (short_five E E' θ h1 h2), h1, h2⟩

lemma card_middle (E : IsExt ι π) : Nat.card G = Nat.card Q * Nat.card N := by
  rw [card_eq_card_quotient_mul_card_subgroup π.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π E.surj).toEquiv, ← E.exact,
    Nat.card_congr (MonoidHom.ofInjective E.inj).toEquiv]

end Basic

/-! ### Extensions by a cyclic group -/

abbrev gen (m : ℕ) : C m := Multiplicative.ofAdd 1

lemma gen_pow_val {m : ℕ} [NeZero m] (x : C m) : gen m ^ (Multiplicative.toAdd x).val = x := by
  apply Multiplicative.toAdd.injective
  simp

lemma toAdd_gen_pow {m : ℕ} (j : ℕ) : Multiplicative.toAdd (gen m ^ j) = (j : ZMod m) := by
  simp

lemma normal_form {N G : Type*} [Group N] [Group G] {m : ℕ} [NeZero m] {ι : N →* G} {π : G →* C m}
    (E : IsExt ι π) {t : G} (ht : π t = gen m) (g : G) :
    ∃ n, ι n * t ^ (Multiplicative.toAdd (π g)).val = g := by
  obtain ⟨n, hn⟩ := mem_of_proj E (g := g * (t ^ (Multiplicative.toAdd (π g)).val)⁻¹)
    (by rw [map_mul, map_inv, map_pow, ht, gen_pow_val, mul_inv_cancel])
  exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩

lemma conj_pow_incl {N G : Type*} [Group N] [Group G] {ι : N →* G} {t : G} {σ : N → N}
    (h : ∀ n, t * ι n * t⁻¹ = ι (σ n)) (k : ℕ) (n : N) : t ^ k * ι n = ι (σ^[k] n) * t ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have e : t * ι n = ι (σ n) * t := by rw [← h, inv_mul_cancel_right]
    rw [pow_succ, mul_assoc, e, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]

lemma pow_split {N G : Type*} [Group N] [Group G] {j : N →* G} {s : G} {m : ℕ} {c : N}
    (hs : s ^ m = j c) (n : N) (k : ℕ) : j n * s ^ k = j (n * c ^ (k / m)) * s ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hs, ← map_pow, ← mul_assoc,
    ← map_mul]

lemma mul_normal {N G : Type*} [Group N] [Group G] {j : N →* G} {s : G} {σ : N → N}
    (hs : ∀ n, s * j n * s⁻¹ = j (σ n)) (n n' : N) (k l : ℕ) :
    (j n * s ^ k) * (j n' * s ^ l) = j (n * σ^[k] n') * s ^ (k + l) := by
  rw [mul_assoc, ← mul_assoc (s ^ k), conj_pow_incl hs, map_mul, pow_add]
  simp only [mul_assoc]

/-- Two extensions by a cyclic group whose lifts of the generator act alike on `N` and have the
same `m`-th power are equivalent. -/
lemma cyclic_eqv {N G G' : Type*} [Group N] [Group G] [Group G'] {m : ℕ} [NeZero m]
    {ι : N →* G} {π : G →* C m} {ι' : N →* G'} {π' : G' →* C m}
    (E : IsExt ι π) (E' : IsExt ι' π') {t : G} {t' : G'} (ht : π t = gen m) (ht' : π' t' = gen m)
    (σ : N → N) (hσ : ∀ n, t * ι n * t⁻¹ = ι (σ n)) (hσ' : ∀ n, t' * ι' n * t'⁻¹ = ι' (σ n))
    (c : N) (hc : t ^ m = ι c) (hc' : t' ^ m = ι' c) : Eqv ι π ι' π' := by
  choose nf hnf using normal_form E ht
  let f : G → G' := fun g => ι' (nf g) * t' ^ (Multiplicative.toAdd (π g)).val
  have key : ∀ n k, f (ι n * t ^ k) = ι' n * t' ^ k := by
    intro n k
    have hk : (Multiplicative.toAdd (π (ι n * t ^ k))).val = k % m := by
      rw [map_mul, proj_incl E, one_mul, map_pow, ht, toAdd_gen_pow, ZMod.val_natCast]
    have hn : nf (ι n * t ^ k) = n * c ^ (k / m) := by
      apply E.inj
      apply mul_right_cancel (b := t ^ (k % m))
      rw [← pow_split hc, ← hk]
      exact hnf _
    simp only [f, hk, hn]
    exact (pow_split hc' n k).symm
  have dec : ∀ g, ∃ n k, g = ι n * t ^ k := fun g => ⟨_, _, (hnf g).symm⟩
  have mul : ∀ a b, f (a * b) = f a * f b := by
    intro a b
    obtain ⟨n, k, rfl⟩ := dec a
    obtain ⟨n', l, rfl⟩ := dec b
    rw [mul_normal hσ, key, key, key, mul_normal hσ']
  have proj : ∀ g, π' (f g) = π g := by
    intro g
    simp only [f, map_mul, proj_incl E', one_mul, map_pow, ht', gen_pow_val]
  exact eqv_of_hom E E' (MonoidHom.mk' f mul) (fun n => by simpa using key n 0) proj

/-! ### Exercise 10 -/

def two4 : C 2 →* C 4 := MonoidHom.mk'
  (fun x => Multiplicative.ofAdd (2 * ((Multiplicative.toAdd x).val : ZMod 4))) (by decide)

def mod42 : C 4 →* C 2 :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

lemma ext4 : IsExt two4 mod42 := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_⟩
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  revert x; decide

/-- x.grp.extensions.extension-problem.10.solution -/
theorem ep10 :
    (∀ α : MulAut (C 2), ∃ m, α = MulAut.conj m) ∧
    IsExt two4 mod42 ∧ (∀ x, two4 x = 1 ∨ two4 x = Multiplicative.ofAdd 2) ∧
    IsEmpty (C 4 ≃* C 2 × C 2) ∧
    (∀ (N G : Type u) [Group N] [Group G] [Subsingleton N] (ι : N →* G) (π : G →* C 2),
      IsExt ι π → Nonempty (G ≃* N × C 2)) := by
  refine ⟨fun α => ⟨1, ?_⟩, ext4, by decide, ⟨fun e => ?_⟩, ?_⟩
  · have h : ∀ x : C 2, x = 1 ∨ x = gen 2 := by decide
    rw [map_one]
    ext x
    rcases h x with rfl | rfl
    · simp
    · rcases h (α (gen 2)) with h' | h'
      · exact absurd (α.injective (h'.trans (map_one α).symm)) (show gen 2 ≠ 1 by decide)
      · rw [MulAut.one_apply]; exact h'
  · have h : ∀ y : C 2 × C 2, y * y = 1 := by decide
    have := h (e (gen 4))
    rw [← map_mul, ← map_one e] at this
    exact absurd (e.injective this) (by decide)
  · intro N G _ _ _ ι π E
    have inj : Function.Injective π := (injective_iff_map_eq_one π).mpr fun g hg => by
      obtain ⟨n, rfl⟩ := mem_of_proj E hg
      rw [Subsingleton.elim n 1, map_one]
    have : Unique N := uniqueOfSubsingleton 1
    exact ⟨(MulEquiv.ofBijective π ⟨inj, E.surj⟩).trans MulEquiv.uniqueProd.symm⟩

/-! ### Exercise 11 -/

section Series

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Arche.Lessons.GroupSeries.JordanHolder

lemma simple_inv : ∀ (A B : Type u) [Group A] [Group B], Nonempty (A ≃* B) → IsSimpleGroup A →
    IsSimpleGroup B := fun A B _ _ e h => isSimpleGroup_invariant A B e h

lemma mult_splice {G : Type u} [Group G] {M : Subgroup G} [M.Normal] (Q : Series (G ⧸ M))
    (T : Series M) (hQ : Q.IsSubnormal) (hT : T.IsSubnormal) (X : Type u) [Group X] :
    multiplicity (splice Q T) X = multiplicity Q X + multiplicity T X := by
  classical
  have hP : ∀ (A B : Type u) [Group A] [Group B], Nonempty (A ≃* B) → Nonempty (A ≃* X) →
      Nonempty (B ≃* X) := fun A B _ _ ⟨e⟩ ⟨f⟩ => ⟨e.symm.trans f⟩
  let p : Fin (Q.length + T.length) → Prop := fun i =>
    FactorHas (fun R _ => Nonempty (R ≃* X)) (tm (splice Q T) i) (tm (splice Q T) (i + 1))
  have h1 : multiplicity (splice Q T) X = Nat.card {i // p i} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [term_castSucc, term_succ]
  have h2 : ∀ {H : Type u} [Group H] (S : Series H), multiplicity S X =
      Nat.card {i : Fin S.length //
        FactorHas (fun R _ => Nonempty (R ≃* X)) (tm S i) (tm S (i + 1))} := by
    intro H _ S
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    rw [term_castSucc, term_succ]
  rw [h1, h2 Q, h2 T,
    ← Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := p) finSumFinEquiv),
    Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  congr 1
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    have f := splice_factor_left hQ T i.2
    exact ⟨factorHas_of_iso hP f, factorHas_of_iso hP (factorIso_symm f)⟩
  · refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ?_)
    have f := splice_factor_right Q hT j.2
    exact ⟨factorHas_of_iso hP f, factorHas_of_iso hP (factorIso_symm f)⟩

/-- x.grp.extensions.extension-problem.11.solution -/
theorem ep11 {N Q G : Type u} [Group N] [Group Q] [Group G] [Finite N] [Finite Q]
    (ι : N →* G) (π : G →* Q) (E : IsExt ι π) :
    (∃ S : Series N, S.IsComposition) ∧ (∃ S : Series Q, S.IsComposition) ∧
    (∃ S : Series G, S.IsComposition) ∧
    (∀ (SN : Series N) (SQ : Series Q) (U : Series G), SN.IsComposition → SQ.IsComposition →
      U.IsComposition → U.length = SN.length + SQ.length ∧
        ∀ (X : Type u) [Group X], multiplicity U X = multiplicity SN X + multiplicity SQ X) ∧
    (Group.IsSolvable G ↔ Group.IsSolvable N ∧ Group.IsSolvable Q) := by
  have eN : N ≃* π.ker := (MonoidHom.ofInjective E.inj).trans (MulEquiv.subgroupCongr E.exact)
  have eQ : Q ≃* G ⧸ π.ker := (QuotientGroup.quotientKerEquivOfSurjective π E.surj).symm
  have mk : ∀ (SN : Series N) (SQ : Series Q), SN.IsComposition → SQ.IsComposition →
      ∃ W : Series G, W.IsComposition ∧ W.length = SN.length + SQ.length ∧
        ∀ (X : Type u) [Group X], multiplicity W X = multiplicity SN X + multiplicity SQ X := by
    intro SN SQ hN hQ
    have hT : (transport SN eN).IsComposition := transport_factorsHave simple_inv hN eN
    have hR : (transport SQ eQ).IsComposition := transport_factorsHave simple_inv hQ eQ
    refine ⟨splice (transport SQ eQ) (transport SN eN), splice_factorsHave simple_inv hR hT, ?_, ?_⟩
    · show SQ.length + SN.length = _
      omega
    · intro X _
      rw [mult_splice _ _ (isSubnormal_of_factorsHave hR) (isSubnormal_of_factorsHave hT),
        ← multiplicity_of_equivalent (transport_equivalent (isSubnormal_of_factorsHave hQ) eQ),
        ← multiplicity_of_equivalent (transport_equivalent (isSubnormal_of_factorsHave hN) eN),
        add_comm]
  obtain ⟨SN, hN⟩ := exists_composition_by_descent N
  obtain ⟨SQ, hQ⟩ := exists_composition_by_descent Q
  have : Finite G := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_middle E]
    exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  refine ⟨⟨SN, hN⟩, ⟨SQ, hQ⟩, ?_, ?_, ?_⟩
  · obtain ⟨W, hW, _⟩ := mk SN SQ hN hQ
    exact ⟨W, hW⟩
  · intro SN SQ U hN hQ hU
    obtain ⟨W, hW, hl, hm⟩ := mk SN SQ hN hQ
    have c := by_order U W hU hW
    exact ⟨c.length_eq.trans hl, fun X _ => (c.multiplicity_eq X).trans (hm X)⟩
  · constructor
    · intro h
      exact ⟨Group.isSolvable_of_isSolvable_injective E.inj, Group.isSolvable_of_surjective E.surj⟩
    · rintro ⟨h1, h2⟩
      exact Group.isSolvable_of_ker_le_range ι π E.exact.ge

end Series

/-! ### Exercise 12 -/

def four8 : C 2 →* C 8 := MonoidHom.mk'
  (fun x => Multiplicative.ofAdd (4 * ((Multiplicative.toAdd x).val : ZMod 8))) (by decide)

def mod84 : C 8 →* C 4 :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)).toAddMonoidHom

lemma ext8 : IsExt four8 mod84 := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_⟩
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  revert x; decide

lemma ext42 : IsExt (MonoidHom.inr (C 4) (C 2)) (MonoidHom.fst (C 4) (C 2)) := by
  refine ⟨fun a b h => congrArg Prod.snd h, fun x => ⟨(x, 1), rfl⟩, ?_⟩
  ext ⟨a, b⟩
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg Prod.fst hy).symm
  · rintro (h : a = 1)
    exact ⟨b, by rw [h]; rfl⟩

lemma data12 {G : Type u} [Group G] {ι : C 2 →* G} {π : G →* C 4} (E : IsExt ι π) :
    ∃ t c, π t = gen 4 ∧ (∀ n, t * ι n * t⁻¹ = ι n) ∧ t ^ 4 = ι c ∧
      (c = 1 ↔ ∀ g : G, g ^ 4 = 1) := by
  have two : ∀ x : C 2, x = 1 ∨ x = gen 2 := by decide
  have central : ∀ (g : G) n, g * ι n * g⁻¹ = ι n := by
    intro g n
    obtain ⟨m, hm⟩ := conj_mem_incl E g n
    rw [← hm]
    congr 1
    rcases two n with rfl | rfl
    · rw [map_one, mul_one, mul_inv_cancel] at hm
      exact E.inj (hm.trans (map_one ι).symm)
    · rcases two m with rfl | h
      · rw [map_one] at hm
        have := conj_eq_one_iff.mp hm.symm
        exact (E.inj (this.trans (map_one ι).symm)).symm
      · exact h
  obtain ⟨t, ht⟩ := E.surj (gen 4)
  obtain ⟨c, hc⟩ := mem_of_proj E (g := t ^ 4) (by rw [map_pow, ht]; decide)
  refine ⟨t, c, ht, central t, hc.symm, fun h g => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := normal_form E ht g
    have com : Commute (ι n) t := by
      have := central t n
      exact (mul_inv_eq_iff_eq_mul.mp this).symm
    have n4 : ∀ x : C 2, x ^ 4 = 1 := by decide
    rw [← hn, (com.pow_right _).mul_pow, ← map_pow, n4, map_one, one_mul, ← pow_mul, mul_comm,
      pow_mul, ← hc, h, map_one, one_pow]
  · exact E.inj (by rw [hc, h, map_one])

lemma main12 {G G' : Type*} [Group G] [Group G'] {ι : C 2 →* G} {π : G →* C 4}
    {ι' : C 2 →* G'} {π' : G' →* C 4} (E : IsExt ι π) (E' : IsExt ι' π')
    (h : (∀ g : G, g ^ 4 = 1) ↔ (∀ g : G', g ^ 4 = 1)) : Eqv ι π ι' π' := by
  have two : ∀ x y : C 2, (x = 1 ↔ y = 1) → x = y := by decide
  obtain ⟨t, c, ht, hs, hc, h1⟩ := data12 E
  obtain ⟨t', c', ht', hs', hc', h1'⟩ := data12 E'
  have : c = c' := two _ _ (h1.trans (h.trans h1'.symm))
  subst this
  exact cyclic_eqv E E' ht ht' id hs hs' c hc hc'

/-- x.grp.extensions.extension-problem.12.solution -/
theorem ep12 :
    (∀ (G G' : Type u) [Group G] [Group G'] (ι : C 2 →* G) (π : G →* C 4) (ι' : C 2 →* G')
      (π' : G' →* C 4), IsExt ι π → IsExt ι' π' → Nonempty (G ≃* G') → Eqv ι π ι' π') ∧
    IsExt four8 mod84 ∧ IsExt (MonoidHom.inr (C 4) (C 2)) (MonoidHom.fst (C 4) (C 2)) ∧
    IsEmpty (C 8 ≃* C 4 × C 2) ∧
    (∀ (G : Type u) [Group G] (ι : C 2 →* G) (π : G →* C 4), IsExt ι π →
      Eqv ι π four8 mod84 ∨ Eqv ι π (MonoidHom.inr (C 4) (C 2)) (MonoidHom.fst (C 4) (C 2))) := by
  refine ⟨?_, ext8, ext42, ⟨fun e => ?_⟩, ?_⟩
  · intro G G' _ _ ι π ι' π' E E' ⟨e⟩
    refine main12 E E' ⟨fun h g => ?_, fun h g => ?_⟩
    · apply e.symm.injective
      rw [map_pow, h, map_one]
    · apply e.injective
      rw [map_pow, h, map_one]
  · have h : ∀ y : C 4 × C 2, y ^ 4 = 1 := by decide
    have := h (e (gen 8))
    rw [← map_pow, ← map_one e] at this
    exact absurd (e.injective this) (by decide)
  · intro G _ ι π E
    have h42 : ∀ g : C 4 × C 2, g ^ 4 = 1 := by decide
    have h8 : ¬ ∀ g : C 8, g ^ 4 = 1 := by decide
    by_cases h : ∀ g : G, g ^ 4 = 1
    · exact Or.inr (main12 E ext42 (iff_of_true h h42))
    · exact Or.inl (main12 E ext8 (iff_of_false h h8))

/-! ### Exercise 13 -/

def i0 : V →* C 4 × C 2 := MonoidHom.prodMap two4 (MonoidHom.id _)

def p0 : C 4 × C 2 →* C 2 := mod42.comp (MonoidHom.fst _ _)

abbrev D4 := DihedralGroup 4

def va : V := (gen 2, 1)
def vb : V := (1, gen 2)

def i1Fun (x : V) : D4 :=
  if x = va then .r 2 else if x = vb then .sr 0 else if x = va * vb then .sr 2 else 1

def i1 : V →* D4 := MonoidHom.mk' i1Fun (by decide)

def piFun : D4 → C 2
  | .r i => Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i)
  | .sr i => Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i)

def p1 : D4 →* C 2 := MonoidHom.mk' piFun (by decide)

/-- The three automorphisms of `V₄` taking the three involutions to `va`. -/
def alFun (k : Fin 3) (x : V) : V :=
  if k = 0 then x else if k = 1 then (x.2, x.1) else (x.1, x.1 * x.2)

def al (k : Fin 3) : V →* V := MonoidHom.mk' (alFun k) (by revert k; decide)

/-- Conjugation by `r` on `{e, r², s, r² s}`, read in `V₄`. -/
def s0 (x : V) : V := (x.1 * x.2, x.2)

/-- One class on `C₂³`, three on `C₄ × C₂`, three on `D₄`. -/
abbrev I := Unit ⊕ Fin 3 ⊕ Fin 3

/-- The action of the lift of the generator in each model. -/
def act : I → V → V
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr k) => fun x => alFun k (s0 (alFun k x))

/-- The square of the chosen lift in each model. -/
def sq : I → V
  | .inl _ => 1
  | .inr (.inl k) => alFun k va
  | .inr (.inr k) => alFun k va

structure Ext2 where
  G : Type
  [grp : Group G]
  ι : V →* G
  π : G →* C 2

attribute [instance] Ext2.grp

def model : I → Ext2
  | .inl _ => ⟨V × C 2, MonoidHom.inl _ _, MonoidHom.snd _ _⟩
  | .inr (.inl k) => ⟨C 4 × C 2, i0.comp (al k), p0⟩
  | .inr (.inr k) => ⟨D4, i1.comp (al k), p1⟩

lemma al_bij (k : Fin 3) : Function.Bijective (al k) := by
  revert k
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

lemma isExt_comp {G : Type*} [Group G] {ι : V →* G} {π : G →* C 2} (E : IsExt ι π) (k : Fin 3) :
    IsExt (ι.comp (al k)) π := by
  refine ⟨E.inj.comp (al_bij k).1, E.surj, ?_⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (al_bij k).2, ← MonoidHom.range_eq_map,
    E.exact]

lemma ext_i0 : IsExt i0 p0 := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_⟩
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  revert x; decide

lemma ext_i1 : IsExt i1 p1 := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_⟩
  ext x
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  revert x; decide

lemma ext_E8 : IsExt (MonoidHom.inl V (C 2)) (MonoidHom.snd V (C 2)) := by
  refine ⟨fun a b h => congrArg Prod.fst h, fun x => ⟨(1, x), rfl⟩, ?_⟩
  ext ⟨a, b⟩
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg Prod.snd hy).symm
  · rintro (h : b = 1)
    exact ⟨a, by rw [h]; rfl⟩

lemma model_ext (i : I) : IsExt (model i).ι (model i).π := by
  rcases i with _ | k | k
  · exact ext_E8
  · exact isExt_comp ext_i0 k
  · exact isExt_comp ext_i1 k

def Data {G : Type} [Group G] (ι : V →* G) (π : G →* C 2) (σ : V → V) (c : V) : Prop :=
  ∃ t : G, π t = gen 2 ∧ (∀ n, t * ι n * t⁻¹ = ι (σ n)) ∧ t ^ 2 = ι c

lemma data_E8 : Data (MonoidHom.inl V (C 2)) (MonoidHom.snd V (C 2)) id 1 := by
  refine ⟨((1, 1), gen 2), rfl, ?_, ?_⟩ <;> decide

lemma data_i0 (k : Fin 3) : Data (i0.comp (al k)) p0 id (alFun k va) := by
  refine ⟨(gen 4, 1), by decide, fun n => ?_, ?_⟩
  · rw [mul_comm (gen 4, (1 : C 2)), mul_inv_cancel_right]; rfl
  · revert k; decide

lemma data_i1 (k : Fin 3) :
    Data (i1.comp (al k)) p1 (fun x => alFun k (s0 (alFun k x))) (alFun k va) := by
  refine ⟨DihedralGroup.r 1, by decide, ?_, ?_⟩
  · revert k; decide
  · revert k; decide

lemma model_data (i : I) : Data (model i).ι (model i).π (act i) (sq i) := by
  rcases i with _ | k | k
  · exact data_E8
  · exact data_i0 k
  · exact data_i1 k

lemma lift_shift {G : Type*} [Group G] {ι : V →* G} {t : G} {σ : V → V} {c : V}
    (hσ : ∀ n, t * ι n * t⁻¹ = ι (σ n)) (hc : t ^ 2 = ι c) (n : V) :
    (∀ m, (t * ι n) * ι m * (t * ι n)⁻¹ = ι (σ m)) ∧ (t * ι n) ^ 2 = ι (σ n * c * n) := by
  have com : ∀ a b : V, a * b = b * a := mul_comm
  refine ⟨fun m => ?_, ?_⟩
  · have e : ι n * ι m * (ι n)⁻¹ = ι m := by
      rw [← map_inv, ← map_mul, ← map_mul, com n, mul_inv_cancel_right]
    rw [show (t * ι n) * ι m * (t * ι n)⁻¹ = t * (ι n * ι m * (ι n)⁻¹) * t⁻¹ by group, e, hσ]
  · rw [map_mul, map_mul, ← hσ, ← hc, pow_two, pow_two]
    group

lemma model_distinct (i j : I) (h : Eqv (model i).ι (model i).π (model j).ι (model j).π) :
    i = j := by
  obtain ⟨θ, h1, h2⟩ := h
  obtain ⟨t, ht, hs, hc⟩ := model_data i
  obtain ⟨u, hu, hs', hc'⟩ := model_data j
  have Ej := model_ext j
  obtain ⟨n, hn⟩ := mem_of_proj Ej (g := u⁻¹ * θ t) (by rw [map_mul, map_inv, h2, ht, hu, inv_mul_cancel])
  have hθ : θ t = u * (model j).ι n := by rw [hn, mul_inv_cancel_left]
  obtain ⟨k1, k2⟩ := lift_shift hs' hc' n
  have a : ∀ m, act i m = act j m := by
    intro m
    apply Ej.inj
    have := congrArg θ (hs m)
    rw [map_mul, map_mul, map_inv, h1, h1, hθ, k1] at this
    exact this.symm
  have b : sq i = act j n * sq j * n := by
    apply Ej.inj
    have := congrArg θ hc
    rw [map_pow, h1, hθ, k2] at this
    exact this.symm
  have fin : ∀ i j : I, (∀ m, act i m = act j m) → (∃ n, sq i = act j n * sq j * n) → i = j := by
    unfold act sq
    decide
  exact fin i j a ⟨n, b⟩

set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- x.grp.extensions.extension-problem.13.solution -/
theorem ep13 :
    Fintype.card I = 7 ∧
    (∀ i, IsExt (model i).ι (model i).π) ∧
    (∀ i j, Eqv (model i).ι (model i).π (model j).ι (model j).π → i = j) ∧
    (∀ (G : Type u) [Group G] (ι : V →* G) (π : G →* C 2), IsExt ι π →
      ∃! i : I, Eqv ι π (model i).ι (model i).π) ∧
    (Nonempty ((model (.inl ())).G ≃* C 2 × C 2 × C 2) ∧
      (∀ k, Nonempty ((model (.inr (.inl k))).G ≃* C 4 × C 2)) ∧
      (∀ k, Nonempty ((model (.inr (.inr k))).G ≃* DihedralGroup 4))) ∧
    (IsEmpty (C 2 × C 2 × C 2 ≃* C 4 × C 2) ∧ IsEmpty (C 2 × C 2 × C 2 ≃* DihedralGroup 4) ∧
      IsEmpty (C 4 × C 2 ≃* DihedralGroup 4)) ∧
    (∀ i, ∃ t : (model i).G, (model i).π t = gen 2 ∧
      (∀ n, t * (model i).ι n * t⁻¹ = (model i).ι (act i n)) ∧ t ^ 2 = (model i).ι (sq i)) ∧
    (∀ k, act (.inr (.inr k)) ≠ id) ∧
    (∀ k l, act (.inr (.inr k)) = act (.inr (.inr l)) → k = l) := by
  refine ⟨rfl, model_ext, model_distinct, ?_, ⟨⟨MulEquiv.prodAssoc⟩, fun _ => ⟨MulEquiv.refl _⟩,
    fun _ => ⟨MulEquiv.refl _⟩⟩, ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩, model_data,
    by unfold act; decide, by unfold act; decide⟩
  · intro G _ ι π E
    have ex : ∃ i : I, Eqv ι π (model i).ι (model i).π := by
      obtain ⟨t, ht⟩ := E.surj (gen 2)
      choose σ hσ using fun n => conj_mem_incl E t n
      replace hσ : ∀ n, t * ι n * t⁻¹ = ι (σ n) := fun n => (hσ n).symm
      obtain ⟨c, hc⟩ := mem_of_proj E (g := t ^ 2) (by rw [map_pow, ht]; decide)
      replace hc : t ^ 2 = ι c := hc.symm
      have mul : ∀ a b, σ (a * b) = σ a * σ b := by
        intro a b
        apply E.inj
        rw [← hσ, map_mul, map_mul, ← hσ, ← hσ]
        group
      have inv : ∀ a, σ (σ a) = a := by
        intro a
        apply E.inj
        have : ι c * ι a * (ι c)⁻¹ = ι a := by
          rw [← map_inv, ← map_mul, ← map_mul, mul_comm c, mul_inv_cancel_right]
        rw [← hc] at this
        rw [← hσ, ← hσ]
        rw [show t * (t * ι a * t⁻¹) * t⁻¹ = t ^ 2 * ι a * (t ^ 2)⁻¹ by
          rw [pow_two]; group]
        exact this
      have fix : σ c = c := by
        apply E.inj
        rw [← hσ, ← hc, pow_two]
        group
      have fin : ∀ s : V → V, (∀ a b, s (a * b) = s a * s b) → (∀ a, s (s a) = a) →
          ∀ c, s c = c → ∃ i : I, (∀ a, act i a = s a) ∧ ∃ n, s n * c * n = sq i := by
        unfold act sq
        decide
      obtain ⟨i, hi, n, hn⟩ := fin σ mul inv c fix
      obtain ⟨u, hu, hs', hc'⟩ := model_data i
      obtain ⟨k1, k2⟩ := lift_shift hσ hc n
      refine ⟨i, cyclic_eqv E (model_ext i) (t := t * ι n) (t' := u)
        (by rw [map_mul, proj_incl E, mul_one, ht]) hu σ k1
        (fun m => by rw [hs', hi]) (sq i) (by rw [k2, hn]) hc'⟩
    obtain ⟨i, hi⟩ := ex
    exact ⟨i, hi, fun j hj => model_distinct j i (hj.symm.trans hi)⟩
  · have h : ∀ y : C 2 × C 2 × C 2, y ^ 2 = 1 := by decide
    have := congrArg e (h (e.symm (gen 4, 1)))
    rw [map_pow, e.apply_symm_apply, map_one] at this
    exact absurd this (by decide)
  · have h : ∀ y : C 2 × C 2 × C 2, y ^ 2 = 1 := by decide
    have := congrArg e (h (e.symm (.r 1)))
    rw [map_pow, e.apply_symm_apply, map_one] at this
    exact absurd this (by decide)
  · have h : ∀ a b : C 4 × C 2, a * b = b * a := fun a b => mul_comm a b
    have := congrArg e (h (e.symm (.r 1)) (e.symm (.sr 0)))
    rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at this
    exact absurd this (by decide)

/-! ### Exercise 14 -/

section P

variable (p : ℕ) [Fact p.Prime]

def mulP : C p →* C (p ^ 2) :=
  AddMonoidHom.toMultiplicative (ZMod.lift p ⟨(AddMonoidHom.mulLeft (p : ZMod (p ^ 2))).comp
    (Int.castAddHom (ZMod (p ^ 2))), by
      have : ((p : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]
      simpa using this⟩)

def modP : C (p ^ 2) →* C p :=
  AddMonoidHom.toMultiplicative
    (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toAddMonoidHom

lemma mulP_int (z : ℤ) : mulP p (Multiplicative.ofAdd (z : ZMod p)) =
    Multiplicative.ofAdd ((p : ZMod (p ^ 2)) * (z : ZMod (p ^ 2))) := by
  simp [mulP]

lemma modP_int (z : ℤ) : modP p (Multiplicative.ofAdd (z : ZMod (p ^ 2))) =
    Multiplicative.ofAdd (z : ZMod p) := by
  simp [modP]

lemma sq_dvd (z : ℤ) : (((p : ℤ) * z : ℤ) : ZMod (p ^ 2)) = 0 ↔ (p : ℤ) ∣ z := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_two, mul_dvd_mul_iff_left hp]

lemma ext_cyc : IsExt (mulP p) (modP p) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have e : x = Multiplicative.ofAdd (z : ZMod p) := by rw [hz]; rfl
    rw [e, mulP_int, ofAdd_eq_one] at hx
    have : (p : ℤ) ∣ z := (sq_dvd p z).mp (by push_cast; exact hx)
    rw [e, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact this
  · intro y
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd (z : ZMod (p ^ 2)), by rw [modP_int, hz]; rfl⟩
  · ext y
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    have e : y = Multiplicative.ofAdd (z : ZMod (p ^ 2)) := by rw [hz]; rfl
    rw [MonoidHom.mem_range, MonoidHom.mem_ker, e, modP_int, ofAdd_eq_one,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨w, hw⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
      have e' : x = Multiplicative.ofAdd (w : ZMod p) := by rw [hw]; rfl
      rw [e', mulP_int] at hx
      have h : ((p * w - z : ℤ) : ZMod (p ^ 2)) = 0 := by
        push_cast
        rw [sub_eq_zero]
        exact congrArg Multiplicative.toAdd hx
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      have h' : (p : ℤ) ∣ p * w - z :=
        dvd_trans (by rw [Nat.cast_pow]; exact dvd_pow_self (p : ℤ) two_ne_zero) h
      exact (dvd_sub_right (dvd_mul_right _ _)).mp h'
    · rintro ⟨w, rfl⟩
      exact ⟨Multiplicative.ofAdd (w : ZMod p), by rw [mulP_int]; push_cast; rfl⟩

lemma pow_p (x : C p) : x ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  simp

variable {p}

lemma comm14 {G : Type*} [Group G] {ι : C p →* G} {π : G →* C p} (E : IsExt ι π) (a b : G) :
    a * b = b * a := by
  have h : Nat.card G = p ^ 2 := by
    rw [card_middle E, show Nat.card (C p) = p from Nat.card_zmod p, pow_two]
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm a b

lemma lift14 {G : Type*} [Group G] {ι : C p →* G} {π : G →* C p} (E : IsExt ι π) :
    ∃ c : C p, ∀ t, π t = gen p → t ^ p = ι c := by
  obtain ⟨t, ht⟩ := E.surj (gen p)
  obtain ⟨c, hc⟩ := mem_of_proj E (g := t ^ p) (by rw [map_pow, pow_p])
  refine ⟨c, fun u hu => ?_⟩
  obtain ⟨n, hn⟩ := mem_of_proj E (g := t⁻¹ * u) (by rw [map_mul, map_inv, ht, hu, inv_mul_cancel])
  have e : u = t * ι n := by rw [hn, mul_inv_cancel_left]
  rw [e, (show Commute t (ι n) from comm14 E _ _).mul_pow, ← map_pow, pow_p, map_one, mul_one, hc]

lemma eqv14 {G G' : Type*} [Group G] [Group G'] {ι : C p →* G} {π : G →* C p} {ι' : C p →* G'}
    {π' : G' →* C p} (E : IsExt ι π) (E' : IsExt ι' π') {c c' : C p}
    (h : ∀ t, π t = gen p → t ^ p = ι c) (h' : ∀ t, π' t = gen p → t ^ p = ι' c') :
    Eqv ι π ι' π' ↔ c = c' := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, ht⟩ := E.surj (gen p)
  obtain ⟨t', ht'⟩ := E'.surj (gen p)
  constructor
  · rintro ⟨θ, h1, h2⟩
    apply E'.inj
    rw [← h1, ← h t ht, map_pow]
    exact h' _ (by rw [h2, ht])
  · rintro rfl
    refine cyclic_eqv E E' ht ht' id (fun n => ?_) (fun n => ?_) c (h t ht) (h' t' ht')
    · rw [comm14 E t, mul_inv_cancel_right]; rfl
    · rw [comm14 E' t', mul_inv_cancel_right]; rfl

lemma ext_prod : IsExt (MonoidHom.inl (C p) (C p)) (MonoidHom.snd (C p) (C p)) := by
  refine ⟨fun a b h => congrArg Prod.fst h, fun x => ⟨(1, x), rfl⟩, ?_⟩
  ext ⟨a, b⟩
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨y, hy⟩
    exact (congrArg Prod.snd hy).symm
  · rintro (h : b = 1)
    exact ⟨a, by rw [h]; rfl⟩

lemma prod_pow (x : C p × C p) : x ^ p = 1 := Prod.ext (pow_p p x.1) (pow_p p x.2)

lemma model_prod : ∀ t : C p × C p, MonoidHom.snd (C p) (C p) t = gen p →
    t ^ p = MonoidHom.inl (C p) (C p) 1 := fun t _ => by rw [prod_pow, map_one]

lemma gen_ne : gen p ≠ 1 := by
  intro h
  rw [ofAdd_eq_one] at h
  exact one_ne_zero h

/-- For `c ≠ 1` there is an extension on `C_{p²}` with invariant `c`. -/
lemma model_cyc (c : C p) (hc : c ≠ 1) : ∃ (ι : C p →* C (p ^ 2)) (π : C (p ^ 2) →* C p),
    IsExt ι π ∧ ∀ t, π t = gen p → t ^ p = ι c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := ext_cyc p
  obtain ⟨d, hd⟩ := lift14 E
  have d1 : d ≠ 1 := by
    intro h
    have h1 := hd (Multiplicative.ofAdd ((1 : ℤ) : ZMod (p ^ 2))) (by rw [modP_int, Int.cast_one])
    rw [h, map_one] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_pow, toAdd_one, toAdd_ofAdd, Int.cast_one, nsmul_one,
      ZMod.natCast_eq_zero_iff] at h2
    have hp := (Fact.out : p.Prime)
    have := Nat.le_of_dvd hp.pos h2
    nlinarith [hp.one_lt]
  have dv : Multiplicative.toAdd d ≠ 0 := fun h => d1 (Multiplicative.toAdd.injective h)
  have cv : Multiplicative.toAdd c ≠ 0 := fun h => hc (Multiplicative.toAdd.injective h)
  let u : (ZMod p)ˣ := (Units.mk0 _ cv)⁻¹ * Units.mk0 _ dv
  let α : C p ≃* C p := AddEquiv.toMultiplicative (AddAut.mulLeft u)
  have hα : α c = d := by
    apply Multiplicative.toAdd.injective
    show (u : ZMod p) * Multiplicative.toAdd c = Multiplicative.toAdd d
    simp only [u, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  refine ⟨(mulP p).comp α.toMonoidHom, modP p,
    ⟨E.inj.comp α.injective, E.surj, ?_⟩, fun t ht => ?_⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (show Function.Surjective α.toMonoidHom
      from α.surjective), ← MonoidHom.range_eq_map, E.exact]
  · rw [hd t ht, ← hα]
    rfl

lemma not_iso : IsEmpty (C (p ^ 2) ≃* C p × C p) := by
  refine ⟨fun e => ?_⟩
  have hp := (Fact.out : p.Prime)
  have h : (gen (p ^ 2)) ^ p = 1 := by
    apply e.injective
    rw [map_pow, prod_pow, map_one]
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_one, toAdd_ofAdd, nsmul_one, ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd hp.pos h2
  nlinarith [hp.one_lt]

lemma middle14 {G : Type*} [Group G] {ι : C p →* G} {π : G →* C p} (E : IsExt ι π) {c : C p}
    (h : ∀ t, π t = gen p → t ^ p = ι c) :
    (c = 1 ↔ Nonempty (G ≃* C p × C p)) ∧ (c ≠ 1 ↔ Nonempty (G ≃* C (p ^ 2))) := by
  have a : c = 1 → Nonempty (G ≃* C p × C p) := by
    intro hc
    obtain ⟨θ, _⟩ := (eqv14 E ext_prod h model_prod).mpr hc
    exact ⟨θ⟩
  have b : c ≠ 1 → Nonempty (G ≃* C (p ^ 2)) := by
    intro hc
    obtain ⟨ι', π', E', h'⟩ := model_cyc c hc
    obtain ⟨θ, _⟩ := (eqv14 E E' h h').mpr rfl
    exact ⟨θ⟩
  have no : Nonempty (G ≃* C p × C p) → Nonempty (G ≃* C (p ^ 2)) → False :=
    fun ⟨x⟩ ⟨y⟩ => (not_iso (p := p)).false (y.symm.trans x)
  refine ⟨⟨a, fun x => ?_⟩, ⟨b, fun y hc => no (a hc) y⟩⟩
  by_contra hc
  exact no x (b hc)

lemma self_count {G : Type*} [Group G] {ι : C p →* G} {π : G →* C p} (E : IsExt ι π) :
    Nat.card {θ : G ≃* G // (∀ n, θ (ι n) = ι n) ∧ ∀ g, π (θ g) = π g} = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have com := comm14 E
  let f : (C p →* C p) → G →* G := fun d => MonoidHom.mk' (fun g => ι (d (π g)) * g) (by
    intro a b
    rw [map_mul π, map_mul d, map_mul ι, mul_assoc, mul_assoc, ← mul_assoc (ι (d (π b))),
      com (ι (d (π b))) a, mul_assoc])
  have f1 : ∀ d n, f d (ι n) = ι n := fun d n => by
    show ι (d (π (ι n))) * ι n = ι n
    rw [proj_incl E, map_one, map_one, one_mul]
  have f2 : ∀ d g, π (f d g) = π g := fun d g => by
    show π (ι (d (π g)) * g) = π g
    rw [map_mul, proj_incl E, one_mul]
  let F : (C p →* C p) → {θ : G ≃* G // (∀ n, θ (ι n) = ι n) ∧ ∀ g, π (θ g) = π g} :=
    fun d => ⟨MulEquiv.ofBijective (f d) (short_five E E (f d) (f1 d) (f2 d)), f1 d, f2 d⟩
  have bij : Function.Bijective F := by
    refine ⟨fun a b h => ?_, fun θ => ?_⟩
    · refine MonoidHom.ext fun x => ?_
      obtain ⟨g, rfl⟩ := E.surj x
      have : ι (a (π g)) * g = ι (b (π g)) * g := DFunLike.congr_fun (congrArg Subtype.val h) g
      exact E.inj (mul_right_cancel this)
    · obtain ⟨θ, h1, h2⟩ := θ
      have ex : ∀ g, ∃ n, ι n = θ g * g⁻¹ := fun g =>
        mem_of_proj E (by rw [map_mul, map_inv, h2, mul_inv_cancel])
      choose δ hδ using ex
      have dep : ∀ g h, π g = π h → δ g = δ h := by
        intro g h e
        obtain ⟨n, hn⟩ := mem_of_proj E (g := h * g⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
        have hh : h = ι n * g := by rw [hn, inv_mul_cancel_right]
        apply E.inj
        rw [hδ, hδ, hh, map_mul, h1, mul_inv_rev, com (ι n), mul_assoc, com g⁻¹,
          mul_inv_cancel_left]
      choose s hs using E.surj
      have hδs : ∀ g, ι (δ (s (π g))) * g = θ g := fun g => by
        rw [dep _ g (hs _), hδ, inv_mul_cancel_right]
      let d : C p →* C p := MonoidHom.mk' (fun x => δ (s x)) (by
        intro x y
        apply E.inj
        apply mul_right_cancel (b := s x * s y)
        have e : π (s x * s y) = x * y := by rw [map_mul, hs, hs]
        have h3 := hδs (s x * s y)
        rw [e] at h3
        rw [h3, map_mul θ, ← hδs, ← hδs, hs, hs, map_mul]
        rw [mul_assoc, mul_assoc, ← mul_assoc (s x), com (s x), mul_assoc])
      exact ⟨d, Subtype.ext (MulEquiv.ext fun g => hδs g)⟩
  rw [← Nat.card_eq_of_bijective F bij]
  have e : Function.Bijective (fun d : C p →* C p => d (gen p)) := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · refine MonoidHom.ext fun x => ?_
      rw [← gen_pow_val x, map_pow, map_pow]
      exact congrArg (· ^ _) h
    · refine ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight (Multiplicative.toAdd y)), ?_⟩
      apply Multiplicative.toAdd.injective
      show (1 : ZMod p) * Multiplicative.toAdd y = _
      rw [one_mul]
  rw [Nat.card_eq_of_bijective _ e]
  exact Nat.card_zmod p

/-- x.grp.extensions.extension-problem.14.solution -/
theorem ep14 (p : ℕ) [Fact p.Prime] :
    -- the invariant of an extension: the `p`-th power of every lift of the generator
    (∀ (G : Type u) [Group G] (ι : C p →* G) (π : G →* C p), IsExt ι π →
      ∃! c : C p, ∀ t, π t = gen p → t ^ p = ι c) ∧
    -- it classifies the extensions up to equivalence
    (∀ (G G' : Type u) [Group G] [Group G'] (ι : C p →* G) (π : G →* C p) (ι' : C p →* G')
      (π' : G' →* C p), IsExt ι π → IsExt ι' π' → ∀ c c' : C p,
      (∀ t, π t = gen p → t ^ p = ι c) → (∀ t, π' t = gen p → t ^ p = ι' c') →
      (Eqv ι π ι' π' ↔ c = c')) ∧
    -- each of the `p` values occurs: once on `C_p × C_p`, the others on `C_{p²}`
    (∃ (ι : C p →* C p × C p) (π : C p × C p →* C p), IsExt ι π ∧
      ∀ t, π t = gen p → t ^ p = ι 1) ∧
    (∀ c : C p, c ≠ 1 → ∃ (ι : C p →* C (p ^ 2)) (π : C (p ^ 2) →* C p),
      IsExt ι π ∧ ∀ t, π t = gen p → t ^ p = ι c) ∧
    Nat.card (C p) = p ∧ Nat.card {c : C p // c ≠ 1} = p - 1 ∧
    -- the middle groups
    (∀ (G : Type u) [Group G] (ι : C p →* G) (π : G →* C p), IsExt ι π → ∀ c : C p,
      (∀ t, π t = gen p → t ^ p = ι c) →
      (c = 1 ↔ Nonempty (G ≃* C p × C p)) ∧ (c ≠ 1 ↔ Nonempty (G ≃* C (p ^ 2)))) ∧
    IsEmpty (C (p ^ 2) ≃* C p × C p) ∧
    -- self-equivalences
    (∀ (G : Type u) [Group G] (ι : C p →* G) (π : G →* C p), IsExt ι π →
      Nat.card {θ : G ≃* G // (∀ n, θ (ι n) = ι n) ∧ ∀ g, π (θ g) = π g} = p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨?_, fun G G' _ _ ι π ι' π' E E' c c' h h' => eqv14 E E' h h',
    ⟨_, _, ext_prod, model_prod⟩, model_cyc, Nat.card_zmod p, ?_,
    fun G _ ι π E c h => middle14 E h, not_iso, fun G _ ι π E => self_count E⟩
  · intro G _ ι π E
    obtain ⟨c, hc⟩ := lift14 E
    obtain ⟨t, ht⟩ := E.surj (gen p)
    exact ⟨c, hc, fun d hd => E.inj ((hd t ht).symm.trans (hc t ht))⟩
  · have : Fintype (C p) := inferInstanceAs (Fintype (Multiplicative (ZMod p)))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    congr 1
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_zmod p

end P

/-! ### Exercise 15 -/

/-- x.grp.extensions.extension-problem.15.solution -/
theorem ep15 {N : Type u} {Q : Type v} {G : Type w} [CommGroup N] [Group Q] [Group G]
    (ι : N →* G) (π : G →* Q) (E : IsExt ι π) (act : Q → N → N)
    (hact : ∀ g n, ι (act (π g) n) = g * ι n * g⁻¹) :
    ∃ (D : Subgroup (Q → N)) (S : Subgroup (MulAut G)),
      (∀ d, d ∈ D ↔ ∀ x y, d (x * y) = d x * act x (d y)) ∧
      (∀ θ : MulAut G, θ ∈ S ↔ (∀ n, θ (ι n) = ι n) ∧ ∀ g, π (θ g) = π g) ∧
      (∀ θ : G →* G, (∀ n, θ (ι n) = ι n) → (∀ g, π (θ g) = π g) → Function.Bijective θ) ∧
      (∃ Φ : D ≃* S, ∀ (d : D) g, (Φ d : MulAut G) g = ι ((d : Q → N) (π g)) * g) ∧
      ((∀ x n, act x n = n) → ∀ d, d ∈ D ↔ ∀ x y, d (x * y) = d x * d y) := by
  have act_mul : ∀ x a b, act x (a * b) = act x a * act x b := by
    intro x a b
    obtain ⟨g, rfl⟩ := E.surj x
    apply E.inj
    rw [map_mul ι (act _ a), hact, hact, hact, map_mul]
    group
  have act_one : ∀ x, act x 1 = 1 := fun x => by
    have := act_mul x 1 1
    rw [mul_one] at this
    exact mul_left_cancel (a := act x 1) (by rw [← this, mul_one])
  have act_inv : ∀ x a, act x a⁻¹ = (act x a)⁻¹ := fun x a =>
    eq_inv_of_mul_eq_one_left (by rw [← act_mul, inv_mul_cancel, act_one])
  let D : Subgroup (Q → N) :=
    { carrier := {d | ∀ x y, d (x * y) = d x * act x (d y)}
      one_mem' := fun x y => by simp [act_one]
      mul_mem' := fun {a b} ha hb x y => by
        simp only [Pi.mul_apply]
        rw [ha, hb, act_mul, mul_mul_mul_comm]
      inv_mem' := fun {a} ha x y => by
        simp only [Pi.inv_apply]
        rw [ha, act_inv, mul_inv] }
  let S : Subgroup (MulAut G) :=
    { carrier := {θ | (∀ n, θ (ι n) = ι n) ∧ ∀ g, π (θ g) = π g}
      one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨fun n => by rw [MulAut.mul_apply, hb.1, ha.1], fun g => by rw [MulAut.mul_apply, ha.2, hb.2]⟩
      inv_mem' := fun {a} ha => by
        have e : ∀ x, a (a⁻¹ x) = x := fun x => a.apply_symm_apply x
        refine ⟨fun n => a.injective ?_, fun g => ?_⟩
        · rw [e, ha.1]
        · rw [← ha.2 (a⁻¹ g), e] }
  have dmul : ∀ d ∈ D, ∀ a b : G, ι (d (π (a * b))) * (a * b) =
      (ι (d (π a)) * a) * (ι (d (π b)) * b) := by
    intro d hd a b
    rw [map_mul π, hd, map_mul ι, hact]
    group
  have f1 : ∀ d ∈ D, ∀ n, ι (d (π (ι n))) * ι n = ι n := by
    intro d hd n
    have : d 1 = 1 := by
      have h := hd 1 1
      have a1 : ∀ a, act 1 a = a := fun a => E.inj (by
        have := hact 1 a
        rwa [map_one π, one_mul, inv_one, mul_one] at this)
      rw [mul_one, a1] at h
      exact mul_left_cancel (a := d 1) (by rw [← h, mul_one])
    rw [proj_incl E, this, map_one, one_mul]
  have f2 : ∀ (d : Q → N) g, π (ι (d (π g)) * g) = π g := fun d g => by
    rw [map_mul, proj_incl E, one_mul]
  have bij : ∀ θ : G →* G, (∀ n, θ (ι n) = ι n) → (∀ g, π (θ g) = π g) → Function.Bijective θ :=
    fun θ h1 h2 => short_five E E θ h1 h2
  let f : D → G →* G := fun d => MonoidHom.mk' (fun g => ι (d.1 (π g)) * g) (dmul d.1 d.2)
  let F : D → S := fun d =>
    ⟨MulEquiv.ofBijective (f d) (bij (f d) (f1 d.1 d.2) (f2 d.1)), f1 d.1 d.2, f2 d.1⟩
  have Fmul : ∀ a b, F (a * b) = F a * F b := by
    intro a b
    apply Subtype.ext
    ext g
    show ι (a.1 (π g) * b.1 (π g)) * g = ι (a.1 (π (ι (b.1 (π g)) * g))) * (ι (b.1 (π g)) * g)
    rw [f2, map_mul, mul_assoc]
  have Fbij : Function.Bijective F := by
    refine ⟨fun a b h => ?_, fun θ => ?_⟩
    · apply Subtype.ext
      funext x
      obtain ⟨g, rfl⟩ := E.surj x
      have : ι (a.1 (π g)) * g = ι (b.1 (π g)) * g :=
        DFunLike.congr_fun (congrArg Subtype.val h) g
      exact E.inj (mul_right_cancel this)
    · obtain ⟨θ, h1, h2⟩ := θ
      have ex : ∀ g, ∃ n, ι n = θ g * g⁻¹ := fun g =>
        mem_of_proj E (by rw [map_mul, map_inv, h2, mul_inv_cancel])
      choose δ hδ using ex
      have dep : ∀ g h, π g = π h → δ g = δ h := by
        intro g h e
        obtain ⟨n, hn⟩ := mem_of_proj E (g := h * g⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
        have hh : h = ι n * g := by rw [hn, inv_mul_cancel_right]
        apply E.inj
        rw [hδ, hδ, hh, map_mul, h1, mul_inv_rev,
          show ι n * θ g * (g⁻¹ * (ι n)⁻¹) = ι n * (θ g * g⁻¹) * (ι n)⁻¹ by group,
          ← hδ, ← map_inv, ← map_mul, ← map_mul, mul_comm n, mul_inv_cancel_right]
      choose s hs using E.surj
      have hδs : ∀ g, ι (δ (s (π g))) * g = θ g := fun g => by
        rw [dep _ g (hs _), hδ, inv_mul_cancel_right]
      have hd : (fun x => δ (s x)) ∈ D := by
        intro x y
        apply E.inj
        apply mul_right_cancel (b := s x * s y)
        have e : π (s x * s y) = x * y := by rw [map_mul, hs, hs]
        have h3 := hδs (s x * s y)
        rw [e] at h3
        have h4 := hact (s x) (δ (s y))
        rw [hs] at h4
        rw [h3, map_mul θ, ← hδs, ← hδs, hs, hs, map_mul, h4]
        group
      exact ⟨⟨_, hd⟩, Subtype.ext (MulEquiv.ext fun g => hδs g)⟩
  refine ⟨D, S, fun _ => Iff.rfl, fun _ => Iff.rfl, bij,
    ⟨MulEquiv.ofBijective (MonoidHom.mk' F Fmul) Fbij, fun _ _ => rfl⟩, fun h d => ?_⟩
  show (∀ x y, d (x * y) = d x * act x (d y)) ↔ _
  simp only [h]

/-! ### Exercises 16 and 17 -/

lemma conj_injective_of_center {N : Type*} [Group N] (h : center N = ⊥) :
    Function.Injective (MulAut.conj : N →* MulAut N) := by
  refine (injective_iff_map_eq_one _).mpr fun m hm => ?_
  have : m ∈ center N := by
    rw [mem_center_iff]
    intro g
    have := DFunLike.congr_fun hm g
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  rwa [h, mem_bot] at this

/-- The conjugation of `G` on `N`. -/
lemma exists_kappa {N Q G : Type*} [Group N] [Group Q] [Group G] {ι : N →* G} {π : G →* Q}
    (E : IsExt ι π) : ∃ κ : G →* MulAut N, ∀ g n, ι (κ g n) = g * ι n * g⁻¹ := by
  have : ι.range.Normal := by rw [E.exact]; infer_instance
  let e := MonoidHom.ofInjective E.inj
  refine ⟨(MulAut.congr e.symm).toMonoidHom.comp MulAut.conjNormal, fun g n => ?_⟩
  have h : ∀ y : ι.range, ι (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  show ι (e.symm (MulAut.conjNormal g (e n))) = _
  rw [h, MulAut.conjNormal_apply]
  rfl

lemma kappa_incl {N G : Type*} [Group N] [Group G] {ι : N →* G} (hι : Function.Injective ι)
    {κ : G →* MulAut N} (hκ : ∀ g n, ι (κ g n) = g * ι n * g⁻¹) (m : N) :
    κ (ι m) = MulAut.conj m := by
  ext n
  apply hι
  rw [hκ, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- x.grp.extensions.extension-problem.16.solution -/
theorem ep16 {N : Type u} {Q : Type v} {G : Type w} [Group N] [Group Q] [Group G]
    (hz : center N = ⊥) (hinn : ∀ α : MulAut N, ∃ m, α = MulAut.conj m)
    (ι : N →* G) (π : G →* Q) (E : IsExt ι π) :
    IsExt (MonoidHom.inl N Q) (MonoidHom.snd N Q) ∧
      Eqv (MonoidHom.inl N Q) (MonoidHom.snd N Q) ι π := by
  have E0 : IsExt (MonoidHom.inl N Q) (MonoidHom.snd N Q) := by
    refine ⟨fun a b h => congrArg Prod.fst h, fun x => ⟨(1, x), rfl⟩, ?_⟩
    ext ⟨a, b⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨y, hy⟩
      exact (congrArg Prod.snd hy).symm
    · rintro (h : b = 1)
      exact ⟨a, by rw [h]; rfl⟩
  refine ⟨E0, Eqv.symm ?_⟩
  obtain ⟨κ, hκ⟩ := exists_kappa E
  let e : N ≃* MulAut N := MulEquiv.ofBijective MulAut.conj
    ⟨conj_injective_of_center hz, fun α => (hinn α).imp fun _ h => h.symm⟩
  refine eqv_of_hom E E0 ((e.symm.toMonoidHom.comp κ).prod π) (fun n => ?_) (fun _ => rfl)
  refine Prod.ext ?_ (proj_incl E n)
  show e.symm (κ (ι n)) = n
  rw [kappa_incl E.inj hκ]
  exact e.symm_apply_apply n

instance conj_normal (N : Type*) [Group N] : (MulAut.conj : N →* MulAut N).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨m, rfl⟩ φ
  refine ⟨φ m, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

abbrev Out (N : Type*) [Group N] := MulAut N ⧸ (MulAut.conj : N →* MulAut N).range

/-- `ψ` is the outer action of the extension `(G, ι, π)`. -/
def IsOuter {N Q G : Type*} [Group N] [Group Q] [Group G] (ι : N →* G) (π : G →* Q)
    (ψ : Q →* Out N) : Prop :=
  ∀ (g : G) (α : MulAut N), (∀ n, ι (α n) = g * ι n * g⁻¹) → ψ (π g) = QuotientGroup.mk α

lemma exists_outer {N Q G : Type*} [Group N] [Group Q] [Group G] {ι : N →* G} {π : G →* Q}
    (E : IsExt ι π) : ∃! ψ : Q →* Out N, IsOuter ι π ψ := by
  obtain ⟨κ, hκ⟩ := exists_kappa E
  let q : G →* Out N := (QuotientGroup.mk' _).comp κ
  have hk : π.ker ≤ q.ker := by
    intro g hg
    obtain ⟨m, rfl⟩ := mem_of_proj E hg
    show (QuotientGroup.mk (κ (ι m)) : Out N) = 1
    rw [kappa_incl E.inj hκ, QuotientGroup.eq_one_iff]
    exact ⟨m, rfl⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective π E.surj
  let ψ : Q →* Out N := (QuotientGroup.lift π.ker q hk).comp e.symm.toMonoidHom
  have hψ : ∀ g, ψ (π g) = q g := by
    intro g
    have : e.symm (π g) = QuotientGroup.mk g := by rw [MulEquiv.symm_apply_eq]; rfl
    show QuotientGroup.lift π.ker q hk (e.symm (π g)) = q g
    rw [this]
    rfl
  have h : IsOuter ι π ψ := by
    intro g α hα
    have : α = κ g := by
      ext n
      exact E.inj (by rw [hα, hκ])
    rw [hψ, this]
    rfl
  refine ⟨ψ, h, fun φ hφ => ?_⟩
  ext x
  obtain ⟨g, rfl⟩ := E.surj x
  rw [hφ g (κ g) (hκ g), h g (κ g) (hκ g)]

section Model

variable {N Q : Type*} [Group N] [Group Q] (ψ : Q →* Out N)

/-- The pairs `(α, q)` with `α` in the class `ψ q`. -/
def PP : Subgroup (MulAut N × Q) :=
  ((QuotientGroup.mk' (MulAut.conj : N →* MulAut N).range).comp (MonoidHom.fst _ _)).eqLocus
    (ψ.comp (MonoidHom.snd _ _))

lemma memP (x : MulAut N × Q) : x ∈ PP ψ ↔ (QuotientGroup.mk x.1 : Out N) = ψ x.2 := Iff.rfl

def pj : N →* PP ψ :=
  ((MulAut.conj : N →* MulAut N).prod (1 : N →* Q)).codRestrict (PP ψ) fun n => by
    rw [memP]
    show (QuotientGroup.mk (MulAut.conj n) : Out N) = ψ 1
    rw [map_one, QuotientGroup.eq_one_iff]
    exact ⟨n, rfl⟩

def pp : PP ψ →* Q := (MonoidHom.snd _ _).comp (PP ψ).subtype

lemma ext_model (hz : center N = ⊥) : IsExt (pj ψ) (pp ψ) := by
  have inj := conj_injective_of_center hz
  refine ⟨fun a b h => inj (congrArg (fun x : PP ψ => x.1.1) h), fun q => ?_, ?_⟩
  · obtain ⟨α, hα⟩ := QuotientGroup.mk_surjective (ψ q)
    exact ⟨⟨(α, q), hα⟩, rfl⟩
  · ext ⟨⟨α, q⟩, h⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨n, hn⟩
      exact (congrArg (fun x : PP ψ => x.1.2) hn).symm
    · rintro (rfl : q = 1)
      rw [memP] at h
      have : α ∈ (MulAut.conj : N →* MulAut N).range := by
        rw [← QuotientGroup.eq_one_iff, h, map_one]
      obtain ⟨n, rfl⟩ := this
      exact ⟨n, rfl⟩

lemma outer_model (hz : center N = ⊥) : IsOuter (pj ψ) (pp ψ) ψ := by
  have inj := conj_injective_of_center hz
  rintro ⟨⟨β, q⟩, h⟩ α hα
  have : α = β := by
    ext n
    have := congrArg (fun x : PP ψ => x.1.1) (hα n)
    have e : MulAut.conj (α n) = β * MulAut.conj n * β⁻¹ := this
    apply inj
    rw [e]
    ext x
    have inv : β (β⁻¹ x) = x := β.apply_symm_apply x
    simp [MulAut.mul_apply, MulAut.conj_apply]
  rw [this]
  exact ((memP ψ _).mp h).symm

lemma eqv_model (hz : center N = ⊥) {H : Type*} [Group H] {i : N →* H} {r : H →* Q}
    (E : IsExt i r) (hE : IsOuter i r ψ) : Eqv i r (pj ψ) (pp ψ) := by
  obtain ⟨κ, hκ⟩ := exists_kappa E
  have hmem : ∀ h : H, (κ.prod r) h ∈ PP ψ := fun h => (hE h (κ h) (hκ h)).symm
  refine eqv_of_hom E (ext_model ψ hz) ((κ.prod r).codRestrict (PP ψ) hmem) (fun n => ?_)
    (fun _ => rfl)
  apply Subtype.ext
  exact Prod.ext (kappa_incl E.inj hκ n) (proj_incl E n)

end Model

/-- x.grp.extensions.extension-problem.17.solution -/
theorem ep17 {N : Type u} {Q : Type v} [Group N] [Group Q] (hz : center N = ⊥) :
    -- every extension has exactly one outer action
    (∀ (G : Type w) [Group G] (ι : N →* G) (π : G →* Q), IsExt ι π →
    ∃! ψ : Q →* Out N, IsOuter ι π ψ) ∧
    -- every homomorphism is the outer action of some extension
    (∀ ψ : Q →* Out N, ∃ (G : Type (max u v)) (_ : Group G) (ι : N →* G) (π : G →* Q),
    IsExt ι π ∧ IsOuter ι π ψ) ∧
    -- two extensions are equivalent exactly when their outer actions agree
    (∀ (G : Type w) (G' : Type w') [Group G] [Group G'] (ι : N →* G) (π : G →* Q)
    (ι' : N →* G') (π' : G' →* Q), IsExt ι π → IsExt ι' π' → ∀ ψ ψ' : Q →* Out N,
    IsOuter ι π ψ → IsOuter ι' π' ψ' → (Eqv ι π ι' π' ↔ ψ = ψ')) := by
  refine ⟨fun G _ ι π E => exists_outer E,
    fun ψ => ⟨PP ψ, inferInstance, pj ψ, pp ψ, ext_model ψ hz, outer_model ψ hz⟩,
    fun G G' _ _ ι π ι' π' E E' ψ ψ' h h' => ?_⟩
  constructor
  · rintro ⟨θ, h1, h2⟩
    ext x
    obtain ⟨g, rfl⟩ := E.surj x
    obtain ⟨κ, hκ⟩ := exists_kappa E
    rw [h g (κ g) (hκ g), ← h2 g]
    refine (h' (θ g) (κ g) fun n => ?_).symm
    rw [← h1, hκ, map_mul, map_mul, map_inv, h1]
  · rintro rfl
    exact (eqv_model ψ hz E h).trans (eqv_model ψ hz E' h').symm

end Arche.Lessons.Sol.L5.B11
