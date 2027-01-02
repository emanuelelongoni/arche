import Mathlib
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Stabilizer
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Swaps

/-! Worked solutions: exceptional isomorphisms 13 to 16 and GL and SL 1 to 4. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Arche.Lessons.Sol.L4.B22

open Matrix Equiv
open Arche.Lessons.CertFour.LinIwasawa
open Arche.Lessons.Astra
open scoped MatrixGroups

/-! ### Exceptional isomorphisms 13 -/

lemma table : ∀ q : Fin 101, 2 ≤ q.val → ∀ n : Fin 11, 3 ≤ n.val →
    (q.val*(q.val^2-1) / Nat.gcd 2 (q.val-1) = Nat.factorial n.val / 2 ↔
      (q.val,n.val) ∈ [(3,4),(4,5),(5,5),(9,6)]) := by decide +kernel

lemma psl_congr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Nonempty (PSL(2,A) ≃* PSL(2,B)) := by
  let f : SL(2,A) ≃* SL(2,B) :=
    { toFun := SpecialLinearGroup.map e.toRingHom
      invFun := SpecialLinearGroup.map e.symm.toRingHom
      left_inv := fun x => by ext i j; simp [SpecialLinearGroup.map]
      right_inv := fun x => by ext i j; simp [SpecialLinearGroup.map]
      map_mul' := map_mul _ }
  refine ⟨QuotientGroup.congr (Subgroup.center _) (Subgroup.center _) f ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  constructor
  · rintro ⟨z, hz, h⟩
    rw [← f.injective h, Subgroup.mem_center_iff]
    intro w
    obtain ⟨v, rfl⟩ := f.surjective w
    change f v * f z = f z * f v
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz]
  · intro h
    refine ⟨x, Subgroup.mem_center_iff.2 fun v => f.injective ?_, rfl⟩
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.1 h (f v)

/-- x.grp.linear.exceptional-isomorphisms.13.solution -/
theorem psl2_orders_alternating :
    (∀ (F : Type) [Field F] [Finite F], Nat.card F ≤ 100 → ∀ n, 3 ≤ n → n ≤ 10 →
      (Nat.card PSL(2,F) = Nat.factorial n / 2 ↔
        (Nat.card F, n) ∈ [(3,4),(4,5),(5,5),(9,6)]) ∧
      (Nat.card PSL(2,F) = Nat.factorial n / 2 →
        Nonempty (PSL(2,F) ≃* alternatingGroup (Fin n)))) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card PSL(2,F) =
      if Nat.card F % 2 = 0 then Nat.card F ^ 3 - Nat.card F
      else (Nat.card F ^ 3 - Nat.card F) / 2) ∧
    (∀ q ∈ [3,4,5,9], ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q) ∧
    Nat.card PSL(2,ZMod 2) = 6 ∧ Nonempty (PSL(2,ZMod 2) ≃* Perm (Fin 3)) := by
  obtain ⟨-, -, -, s2, -, s3, s4, s5, -, -, -, s9⟩ :=
    LinearExceptionalIsomorphisms1.Collect.certificate.{0,0}
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have formula : ∀ (F : Type) [Field F] [Finite F], Nat.card PSL(2,F) =
      if Nat.card F % 2 = 0 then Nat.card F ^ 3 - Nat.card F
      else (Nat.card F ^ 3 - Nat.card F) / 2 := by
    intro F _ _
    have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
    rw [(LinearPslSimple1.Orders.formula (n := 2) F le_rfl).2,
      LinearPslSimple1.Orders.two h2, LinearPslSimple1.Orders.parity h2,
      show Nat.card F * (Nat.card F ^ 2 - 1) = Nat.card F ^ 3 - Nat.card F by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']]
    split <;> simp
  refine ⟨?_, formula, ?_, s2.1, s2.2.2⟩
  · intro F _ _ hq n hn hn'
    have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hc : Nat.card PSL(2,F) =
        Nat.card F * (Nat.card F ^ 2 - 1) / Nat.gcd 2 (Nat.card F - 1) := by
      rw [(LinearPslSimple1.Orders.formula (n := 2) F le_rfl).2,
        LinearPslSimple1.Orders.two h2]
    have key : Nat.card PSL(2,F) = Nat.factorial n / 2 ↔
        (Nat.card F, n) ∈ [(3,4),(4,5),(5,5),(9,6)] := by
      rw [hc]; exact table ⟨Nat.card F, by omega⟩ h2 ⟨n, by omega⟩ hn
    refine ⟨key, fun h => ?_⟩
    have hm := key.1 h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · let : Fintype F := Fintype.ofFinite F
      let e : ZMod 3 ≃+* F := ZMod.ringEquivOfPrime F (by decide)
        (by rw [← Nat.card_eq_fintype_card, q])
      obtain ⟨f⟩ := s3.2.2
      obtain ⟨g⟩ := psl_congr e.symm
      exact ⟨g.trans f⟩
    · obtain ⟨-, r, -, -⟩ := s4 F q
      exact r.2.2
    · let : Fintype F := Fintype.ofFinite F
      let e : ZMod 5 ≃+* F := ZMod.ringEquivOfPrime F (by decide)
        (by rw [← Nat.card_eq_fintype_card, q])
      obtain ⟨f⟩ := s5.2.2
      obtain ⟨g⟩ := psl_congr e.symm
      exact ⟨g.trans f⟩
    · exact (s9 F q).2.2
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨ZMod 3, inferInstance, inferInstance, Nat.card_zmod 3⟩
    · exact ⟨GaloisField 2 2, inferInstance, inferInstance, GaloisField.card 2 2 (by decide)⟩
    · exact ⟨ZMod 5, inferInstance, inferInstance, Nat.card_zmod 5⟩
    · exact ⟨GaloisField 3 2, inferInstance, inferInstance, GaloisField.card 3 2 (by decide)⟩

/-! ### Exceptional isomorphisms 14 and 16 -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open LinearExceptionalIsomorphisms2 in
/-- An element of the copy of `PGL₂(F₅)` that moves at most three points is trivial. -/
lemma small_support (e : Shared.L ≃ Fin 6) (p : Perm (Fin 6)) (hp : p ∈ Shared.H e)
    (h : p.supportFinset.card ≤ 3) : p = 1 := by
  obtain ⟨g, rfl⟩ := hp
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ↥((Shared.act e g).supportFinsetᶜ)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Finset.card_compl]; simp; omega)
  let T : Line.Triple Shared.F := (f.trans (Function.Embedding.subtype _)).trans e.symm.toEmbedding
  have fix : g • T = T := by
    ext i
    apply e.injective
    change e (g • T i) = e (T i)
    have hi := (f i).property
    rw [Finset.mem_compl, Perm.notMem_supportFinset_iff] at hi
    rw [← Shared.at_point, show e (T i) = (f i).val from e.apply_symm_apply _, hi]
  rw [Line.eq_one_of_smul fix, map_one]

lemma prime_type (p : Perm (Fin 6)) {r : ℕ} [Fact r.Prime] (h : orderOf p = r) :
    ∃ k, p.cycleType = Multiset.replicate k r ∧ k * r = p.supportFinset.card ∧ 0 < k := by
  have hr : r.Prime := Fact.out
  have e := Perm.cycleType_of_pow_prime_eq_one (p := r) (σ := p) (by rw [← h]; exact pow_orderOf_eq_one p)
  have s := p.sum_cycleType
  rw [e, Multiset.sum_replicate, smul_eq_mul] at s
  refine ⟨_, e, s, Nat.pos_of_ne_zero fun z => ?_⟩
  rw [z, Multiset.replicate_zero, Perm.cycleType_eq_zero] at e
  rw [e, orderOf_one] at h
  exact hr.one_lt.ne h

lemma support_le (p : Perm (Fin 6)) : p.supportFinset.card ≤ 6 := by
  have := p.supportFinset.card_le_univ
  simpa using this

/-- x.grp.linear.exceptional-isomorphisms.14.solution -/
theorem outer_automorphism_of_s6 :
    Nonempty (LinearExceptionalIsomorphisms2.Shared.L ≃ Fin 6) ∧
    (∀ e : LinearExceptionalIsomorphisms2.Shared.L ≃ Fin 6,
      Nonempty (LinearExceptionalIsomorphisms2.Shared.X e ≃ Fin 6) ∧
      MulAction.IsPretransitive (LinearExceptionalIsomorphisms2.Shared.H e) (Fin 6) ∧
      (∀ p : Fin 6, LinearExceptionalIsomorphisms2.Shared.H e ≠
        MulAction.stabilizer (Perm (Fin 6)) p) ∧
      ∀ b : LinearExceptionalIsomorphisms2.Shared.X e ≃ Fin 6, ∃ α : MulAut (Perm (Fin 6)),
        α.toMonoidHom = b.permCongrHom.toMonoidHom.comp
          (LinearExceptionalIsomorphisms2.Shared.theta e) ∧
        (∀ c : Perm (Fin 6), c.IsThreeCycle → (α c).cycleType = {3,3}) ∧
        (∀ t : Perm (Fin 6), t.IsSwap → (α t).cycleType = {2,2,2}) ∧
        (∀ u : Perm (Fin 6), u.cycleType = {2,2,2} → (α u).IsSwap)) ∧
    (∀ p : Fin 6, (MulAction.stabilizer (Perm (Fin 6)) p).index = 6 ∧
      ∃ b : Perm (Fin 6) ⧸ MulAction.stabilizer (Perm (Fin 6)) p ≃ Fin 6,
        ∀ k : Perm (Fin 6), b.permCongr (MulAction.toPerm k) = k) := by
  obtain ⟨hn, hs⟩ := LinearExceptionalIsomorphisms2.Stabilizer.certificate
  refine ⟨hn, fun e => ?_, fun p => ?_⟩
  · obtain ⟨inj, -, -, -, trans', nofix, bij, num, hα⟩ := hs e
    refine ⟨num, trans', nofix, fun b => ?_⟩
    obtain ⟨α, hα, -, -⟩ := hα b
    have app : ∀ g q, α g (b q) = b (g • q) := by
      intro g q
      have := DFunLike.congr_fun hα g
      change α g = b.permCongr (LinearExceptionalIsomorphisms2.Shared.theta e g) at this
      rw [this, Equiv.permCongr_apply, b.symm_apply_apply]
      rfl
    have swaps : ∀ t : Perm (Fin 6), t.IsSwap → (α t).cycleType = {2,2,2} := by
      intro t ht
      apply LinearExceptionalIsomorphisms2.Swaps.triple (Nat.card_fin 6)
      · obtain ⟨x,y,-,rfl⟩ := ht
        rw [← map_pow, sq, Equiv.swap_mul_self, map_one]
      intro i
      obtain ⟨q, rfl⟩ := b.surjective i
      rw [app]
      exact b.injective.ne (LinearExceptionalIsomorphisms2.Swaps.moves e t ht q)
    have three : ∀ c : Perm (Fin 6), c.IsThreeCycle → (α c).cycleType = {3,3} := by
      intro c hc
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have ho : orderOf (α c) = 3 := by
        rw [MulEquiv.orderOf_eq]; exact hc.orderOf
      have full : (α c).supportFinset = Finset.univ := by
        refine Finset.eq_univ_of_forall fun i => Perm.mem_supportFinset_iff.2 fun h => ?_
        obtain ⟨q, rfl⟩ := b.surjective i
        rw [app] at h
        have h := b.injective h
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hm : g⁻¹ * (c * g) ∈ LinearExceptionalIsomorphisms2.Shared.H e :=
          QuotientGroup.eq.mp h.symm
        rw [← mul_assoc] at hm
        have one := small_support e _ hm (by
          have := Perm.card_supportFinset_conj (σ := g⁻¹) (τ := c)
          rw [inv_inv] at this
          rw [this, hc.card_supportFinset])
        have : c = 1 := by
          have := congrArg (fun z => g * z * g⁻¹) one
          simpa [mul_assoc] using this
        exact hc.isCycle.ne_one this
      obtain ⟨k, hk, hs, -⟩ := prime_type (α c) ho
      rw [full, Finset.card_univ, Fintype.card_fin] at hs
      rw [hk, show k = 2 by omega]
      rfl
    refine ⟨α, hα, three, swaps, fun u hu => ?_⟩
    have sg : ∀ g, Perm.sign (α g) = Perm.sign g := by
      have h := Perm.eq_sign_of_surjective_hom
        (s := (Perm.sign : Perm (Fin 6) →* ℤˣ).comp α.toMonoidHom)
        (Perm.sign_surjective (Fin 6) |>.comp α.surjective)
      intro g
      exact DFunLike.congr_fun h g
    have ou : orderOf u = 2 := by
      rw [← Perm.lcm_cycleType, hu]; decide
    have su : Perm.sign u = -1 := by
      rw [Perm.sign_of_cycleType, hu]; rfl
    obtain ⟨g, hg⟩ := α.surjective u
    -- transpositions and triple transpositions are equinumerous
    have card : (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {2}).card =
        (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {2,2,2}).card := by
      have a := Perm.card_of_cycleType (Fin 6) {2}
      have c := Perm.card_of_cycleType (Fin 6) {2,2,2}
      rw [a, c]
      decide
    have swap_type : ∀ t : Perm (Fin 6), t.cycleType = {2} ↔ t.IsSwap := by
      intro t
      rw [← Perm.card_supportFinset_eq_two]
      constructor
      · intro h
        rw [← t.sum_cycleType, h]; rfl
      · intro h
        obtain ⟨x,y,hxy,rfl⟩ := Perm.card_supportFinset_eq_two.1 h
        exact Perm.IsSwap.isCycle ⟨x,y,hxy,rfl⟩ |>.cycleType.trans (by rw [h])
    have image : (Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {2}).image α =
        Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {2,2,2} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, swaps t ((swap_type t).1 ht.2)⟩
      · rw [Finset.card_image_of_injective _ α.injective, card]
    have mem : u ∈ Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {2,2,2} := by
      simp [hu]
    rw [← image, Finset.mem_image] at mem
    obtain ⟨t, ht, htu⟩ := mem
    rw [Finset.mem_filter] at ht
    -- α permutes the odd involutions, so α u is a transposition
    have odd2 : ∀ x : Perm (Fin 6), orderOf x = 2 → Perm.sign x = -1 →
        x.IsSwap ∨ x.cycleType = {2,2,2} := by
      intro x hx hs
      have : Fact (Nat.Prime 2) := ⟨by decide⟩
      obtain ⟨k, hk, hsum, hpos⟩ := prime_type x hx
      have := support_le x
      have hk3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk3 with rfl | rfl | rfl
      · exact Or.inl ((swap_type x).1 hk)
      · rw [Perm.sign_of_cycleType, hk] at hs
        exact absurd hs (by decide)
      · exact Or.inr hk
    have oa : orderOf (α u) = 2 := by rw [MulEquiv.orderOf_eq, ou]
    rcases odd2 _ oa (by rw [sg, su]) with h | h
    · exact h
    have mem : α u ∈ Finset.univ.filter fun g : Perm (Fin 6) => g.cycleType = {2,2,2} := by
      simp [h]
    rw [← image, Finset.mem_image] at mem
    obtain ⟨s, hs, hsu⟩ := mem
    rw [Finset.mem_filter] at hs
    have := α.injective hsu
    rw [this, hu] at hs
    exact absurd hs.2 (by decide)
  · have tr : ∀ x : Fin 6, ∃ g : Perm (Fin 6), g p = x := fun x => ⟨swap p x, swap_apply_left _ _⟩
    let f : Perm (Fin 6) ⧸ MulAction.stabilizer (Perm (Fin 6)) p → Fin 6 :=
      MulAction.ofQuotientStabilizer (Perm (Fin 6)) p
    have fb : Function.Bijective f := by
      refine ⟨MulAction.injective_ofQuotientStabilizer _ _, fun x => ?_⟩
      obtain ⟨g, hg⟩ := tr x
      exact ⟨QuotientGroup.mk g, hg⟩
    let b := Equiv.ofBijective f fb
    refine ⟨?_, b, fun k => ?_⟩
    · rw [Subgroup.index_eq_card, Nat.card_congr b, Nat.card_fin]
    ext x
    obtain ⟨q, rfl⟩ := b.surjective x
    rw [Equiv.permCongr_apply, b.symm_apply_apply]
    congr 1
    exact MulAction.ofQuotientStabilizer_smul (Perm (Fin 6)) p k q

/-- x.grp.linear.exceptional-isomorphisms.16.solution -/
theorem cycle_types_on_projective_line :
    Nonempty (Perm (Fin 5) ≃* PGL(2,ZMod 5)) ∧
    Nonempty (OnePoint (ZMod 5) ≃ Fin 6) ∧
    (∀ (φ : Perm (Fin 5) ≃* PGL(2,ZMod 5)) (e : OnePoint (ZMod 5) ≃ Fin 6) (s : Perm (Fin 5)),
      let x : Perm (Fin 6) := e.permCongr (MulAction.toPerm (φ s))
      (s.cycleType = {} → x.cycleType = {}) ∧
      (s.cycleType = {2} → x.cycleType = {2,2,2}) ∧
      (s.cycleType = {2,2} → x.cycleType = {2,2}) ∧
      (s.cycleType = {3} → x.cycleType = {3,3}) ∧
      (s.cycleType = {3,2} → x.cycleType = {6}) ∧
      (s.cycleType = {4} → x.cycleType = {4}) ∧
      (s.cycleType = {5} → x.cycleType = {5})) ∧
    (∀ s : Perm (Fin 5), s.cycleType ∈
      ([{}, {2}, {2,2}, {3}, {3,2}, {4}, {5}] : List (Multiset ℕ))) ∧
    ([{}, {2}, {2,2}, {3}, {3,2}, {4}, {5}] : List (Multiset ℕ)).map
      (fun t => (Finset.univ.filter fun s : Perm (Fin 5) => s.cycleType = t).card) =
      [1,10,15,20,20,30,24] := by
  have sizes : ([{}, {2}, {2,2}, {3}, {3,2}, {4}, {5}] : List (Multiset ℕ)).map
      (fun t => (Finset.univ.filter fun s : Perm (Fin 5) => s.cycleType = t).card) =
      [1,10,15,20,20,30,24] := by
    simp only [List.map_cons, List.map_nil]
    have h0 : (Finset.univ.filter fun s : Perm (Fin 5) => s.cycleType = {}).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨1, ?_⟩
      ext s
      simp
    rw [h0, Perm.card_of_cycleType (Fin 5) {2}, Perm.card_of_cycleType (Fin 5) {2,2},
      Perm.card_of_cycleType (Fin 5) {3}, Perm.card_of_cycleType (Fin 5) {3,2},
      Perm.card_of_cycleType (Fin 5) {4}, Perm.card_of_cycleType (Fin 5) {5}]
    decide
  refine ⟨?_, ?_, ?_, ?_, sizes⟩
  · obtain ⟨-, -, -, -, -, -, -, -, s, -⟩ := LinearExceptionalIsomorphisms1.Collect.certificate.{0,0}
    obtain ⟨f⟩ := s.2.2
    exact ⟨f.symm⟩
  · exact LinearExceptionalIsomorphisms2.Shared.numbered
  · intro φ e s x
    set f : Perm (Fin 5) →* Perm (Fin 6) :=
      (LinearExceptionalIsomorphisms2.Shared.act e).comp φ.toMonoidHom with hf
    have fx : ∀ t, e.permCongr (MulAction.toPerm (φ t)) = f t := fun t => rfl
    have inj : Function.Injective f :=
      (LinearExceptionalIsomorphisms2.Shared.faithful e).comp φ.injective
    have mem : ∀ t, f t ∈ LinearExceptionalIsomorphisms2.Shared.H e := fun t => ⟨φ t, rfl⟩
    have big : ∀ t : Perm (Fin 5), f t ≠ 1 → 3 < (f t).supportFinset.card := fun t h => by
      by_contra c
      exact h (small_support e _ (mem t) (by omega))
    have sg : ∀ t, Perm.sign (f t) = Perm.sign t := by
      -- z ↦ 2z is an odd permutation of the six points
      let two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
      have odd : Perm.sign (LinearExceptionalIsomorphisms2.Shared.act e (Line.aff two 0)) = -1 := by
        have h1 : LinearExceptionalIsomorphisms2.Shared.act e (Line.aff two 0) =
            e.permCongr (Equiv.optionCongr (Units.mulLeft two)) := by
          have h2 : (MulAction.toPerm (Line.aff two 0) : Perm (OnePoint (ZMod 5))) =
              Equiv.optionCongr (Units.mulLeft two) := by
            apply Equiv.ext
            intro z
            induction z using OnePoint.rec with
            | infty =>
              change Line.aff two 0 • (OnePoint.infty : OnePoint (ZMod 5)) = OnePoint.infty
              exact Line.aff_infty _ _
            | coe z =>
              change Line.aff two 0 • (z : OnePoint (ZMod 5)) = (((two : ZMod 5) * z : ZMod 5) : OnePoint (ZMod 5))
              rw [Line.aff_coe, add_zero]
          rw [← h2]; rfl
        rw [h1]
        refine (Perm.sign_permCongr e _).trans ((Equiv.optionCongr_sign (Units.mulLeft two)).trans ?_)
        decide
      have surj : Function.Surjective ((Perm.sign : Perm (Fin 6) →* ℤˣ).comp f) := by
        intro z
        rcases Int.units_eq_one_or z with rfl | rfl
        · exact ⟨1, by simp⟩
        · refine ⟨φ.symm (Line.aff two 0), ?_⟩
          simp only [hf, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
          exact odd
      have h := Perm.eq_sign_of_surjective_hom surj
      intro t
      exact DFunLike.congr_fun h t
    have data : ∀ (t : Multiset ℕ), s.cycleType = t →
        orderOf (f s) = t.lcm ∧ Perm.sign (f s) = (-1) ^ (t.sum + t.card) := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rw [orderOf_injective f inj, ← Perm.lcm_cycleType, ht]
      · rw [sg, Perm.sign_of_cycleType, ht]
    have prime : ∀ r : ℕ, r.Prime → orderOf (f s) = r →
        ∃ k, (f s).cycleType = Multiset.replicate k r ∧ k * r = (f s).supportFinset.card ∧
          3 < k * r ∧ k * r ≤ 6 := by
      intro r hr ho
      have : Fact r.Prime := ⟨hr⟩
      obtain ⟨k, hk, hs, -⟩ := prime_type (f s) ho
      have ne : f s ≠ 1 := fun h => hr.one_lt.ne (by rw [h, orderOf_one] at ho; exact ho)
      exact ⟨k, hk, hs, by rw [hs]; exact big s ne, by rw [hs]; exact support_le _⟩
    have two : orderOf (f s) = 2 → (Perm.sign (f s) = -1 → (f s).cycleType = {2,2,2}) ∧
        (Perm.sign (f s) = 1 → (f s).cycleType = {2,2}) := by
      intro ho
      obtain ⟨k, hk, -, l, u⟩ := prime 2 (by decide) ho
      have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl
      · refine ⟨fun h => ?_, fun _ => hk⟩
        rw [Perm.sign_of_cycleType, hk] at h
        exact absurd h (by decide)
      · refine ⟨fun _ => hk, fun h => ?_⟩
        rw [Perm.sign_of_cycleType, hk] at h
        exact absurd h (by decide)
    have three : orderOf (f s) = 3 → (f s).cycleType = {3,3} := by
      intro ho
      obtain ⟨k, hk, -, l, u⟩ := prime 3 (by decide) ho
      rw [hk, show k = 2 by omega]; rfl
    have mem26 : ∀ n ∈ (f s).cycleType, 2 ≤ n ∧ n ∣ orderOf (f s) := fun n hn =>
      ⟨Perm.two_le_of_mem_cycleType hn, Perm.dvd_of_mem_cycleType hn⟩
    have sumle : (f s).cycleType.sum ≤ 6 := by
      rw [Perm.sum_cycleType]; exact support_le _
    change (_ → (f s).cycleType = {}) ∧ (_ → (f s).cycleType = _) ∧ (_ → (f s).cycleType = _) ∧
      (_ → (f s).cycleType = _) ∧ (_ → (f s).cycleType = _) ∧ (_ → (f s).cycleType = _) ∧
      (_ → (f s).cycleType = _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [Perm.cycleType_eq_zero.1 h, map_one, Perm.cycleType_one]; rfl
    · intro h
      obtain ⟨o, g⟩ := data _ h
      exact (two (o.trans (by decide))).1 (g.trans (by decide))
    · intro h
      obtain ⟨o, g⟩ := data _ h
      exact (two (o.trans (by decide))).2 (g.trans (by decide))
    · intro h
      obtain ⟨o, -⟩ := data _ h
      exact three (o.trans (by decide))
    · intro h
      obtain ⟨o, g⟩ := data _ h
      replace o : orderOf (f s) = 6 := o.trans (by decide)
      by_cases h6 : 6 ∈ (f s).cycleType
      · obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem h6
        have : m = 0 := by
          refine Multiset.eq_zero_of_forall_notMem fun n hn => ?_
          have := (mem26 n (by rw [hm]; exact Multiset.mem_cons_of_mem hn)).1
          have := Multiset.le_sum_of_mem hn
          rw [hm, Multiset.sum_cons] at sumle
          omega
        rw [hm, this]; rfl
      exfalso
      have dvd : ∀ n ∈ (f s).cycleType, n = 2 ∨ n = 3 := by
        intro n hn
        obtain ⟨l, d⟩ := mem26 n hn
        rw [o] at d
        have := Nat.le_of_dvd (by decide) d
        have : n ≠ 6 := fun e => h6 (e ▸ hn)
        interval_cases n <;> first | omega | exact absurd d (by decide)
      have lcm := Perm.lcm_cycleType (f s)
      rw [o] at lcm
      have h2 : 2 ∈ (f s).cycleType := by
        by_contra c
        have : (f s).cycleType.lcm ∣ 3 := Multiset.lcm_dvd.2 fun n hn => by
          rcases dvd n hn with rfl | rfl
          · exact absurd hn c
          · exact dvd_rfl
        rw [lcm] at this
        exact absurd this (by decide)
      have h3 : 3 ∈ (f s).cycleType := by
        by_contra c
        have : (f s).cycleType.lcm ∣ 2 := Multiset.lcm_dvd.2 fun n hn => by
          rcases dvd n hn with rfl | rfl
          · exact dvd_rfl
          · exact absurd hn c
        rw [lcm] at this
        exact absurd this (by decide)
      obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem h2
      rw [hm, Multiset.mem_cons] at h3
      obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem (h3.resolve_left (by decide))
      have : m' = 0 := by
        refine Multiset.eq_zero_of_forall_notMem fun n hn => ?_
        have := (mem26 n (by
          rw [hm, hm']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hn))).1
        have := Multiset.le_sum_of_mem hn
        rw [hm, hm', Multiset.sum_cons, Multiset.sum_cons] at sumle
        omega
      rw [this] at hm'
      have c5 : (f s).supportFinset.card = 5 := by
        rw [← Perm.sum_cycleType, hm, hm']; rfl
      have o3 : orderOf (f s ^ 2) = 3 := by
        rw [orderOf_pow, o]; decide
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      obtain ⟨k, -, hs, -⟩ := prime_type _ o3
      have ne : f s ^ 2 ≠ 1 := fun e => by rw [e, orderOf_one] at o3; exact absurd o3 (by decide)
      have l : 3 < (f s ^ 2).supportFinset.card := by
        by_contra c
        exact ne (small_support e _ (pow_mem (mem s) 2) (by omega))
      have := Finset.card_le_card (Perm.supportFinset_pow_subset (f s) 2)
      omega
    · intro h
      obtain ⟨o, g⟩ := data _ h
      replace o : orderOf (f s) = 4 := o.trans (by decide)
      replace g : Perm.sign (f s) = -1 := g.trans (by decide)
      have dvd : ∀ n ∈ (f s).cycleType, n = 2 ∨ n = 4 := by
        intro n hn
        obtain ⟨l, d⟩ := mem26 n hn
        rw [o] at d
        have := Nat.le_of_dvd (by decide) d
        interval_cases n <;> first | omega | exact absurd d (by decide)
      have h4 : 4 ∈ (f s).cycleType := by
        by_contra c
        have : (f s).cycleType.lcm ∣ 2 := Multiset.lcm_dvd.2 fun n hn => by
          rcases dvd n hn with rfl | rfl
          · exact dvd_rfl
          · exact absurd hn c
        rw [Perm.lcm_cycleType, o] at this
        exact absurd this (by decide)
      obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem h4
      rw [hm, Multiset.sum_cons] at sumle
      by_cases m0 : m = 0
      · rw [hm, m0]; rfl
      exfalso
      obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero m0
      obtain ⟨m', hm'⟩ := Multiset.exists_cons_of_mem hn
      have n2 : n = 2 := by
        have := Multiset.le_sum_of_mem hn
        rcases dvd n (by rw [hm]; exact Multiset.mem_cons_of_mem hn) with r | r <;> omega
      have : m' = 0 := by
        refine Multiset.eq_zero_of_forall_notMem fun k hk => ?_
        have := (mem26 k (by
          rw [hm, hm']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hk))).1
        have := Multiset.le_sum_of_mem hk
        rw [hm', Multiset.sum_cons] at sumle
        omega
      rw [Perm.sign_of_cycleType, hm, hm', this, n2] at g
      exact absurd g (by decide)
    · intro h
      obtain ⟨o, -⟩ := data _ h
      obtain ⟨k, hk, -, l, u⟩ := prime 5 (by decide) (o.trans (by decide))
      rw [hk, show k = 1 by omega]; rfl
  · intro s
    let T : List (Multiset ℕ) := [{}, {2}, {2,2}, {3}, {3,2}, {4}, {5}]
    let S := T.toFinset.biUnion fun t => Finset.univ.filter fun s : Perm (Fin 5) => s.cycleType = t
    have : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion, List.sum_toFinset _ (by decide : T.Nodup)]
      · rw [sizes, Fintype.card_perm]; rfl
      · intro a _ b _ ab
        exact Finset.disjoint_filter.2 fun x _ ha hb => ab (ha.symm.trans hb)
    have hs : s ∈ S := this ▸ Finset.mem_univ s
    obtain ⟨t, ht, hs⟩ := Finset.mem_biUnion.1 hs
    rw [Finset.mem_filter] at hs
    rw [hs.2]
    exact List.mem_toFinset.1 ht


/-! ### Exceptional isomorphisms 15 -/

section fifteen
variable {F : Type*} [Field F]

/-- A matrix with no eigenvalue-free escape: a quadratic annihilator without roots cannot hold on
all of `F³`. -/
lemma no_quadratic (M : Matrix (Fin 3) (Fin 3) F) (ε : F) (h : M * M + ε • M + 1 = 0)
    (nr : ∀ t : F, t * t + ε * t + 1 ≠ 0) : False := by
  set a : (Fin 3 → F) →ₗ[F] (Fin 3 → F) := Matrix.toLin' M with ha
  have rel : ∀ u, a (a u) = -(ε • a u) - u := by
    intro u
    have := congrArg (fun N : Matrix (Fin 3) (Fin 3) F => N *ᵥ u) h
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
      ← Matrix.mulVec_mulVec] at this
    simp only [ha, Matrix.toLin'_apply]
    linear_combination (norm := module) this
  have eig : ∀ (t : F) (u : Fin 3 → F), a u = t • u → u = 0 := by
    intro t u hu
    have e := rel u
    rw [hu, map_smul, hu] at e
    have : (t * t + ε * t + 1) • u = 0 := by
      linear_combination (norm := module) e
    exact (smul_eq_zero.1 this).resolve_left (nr t)
  have indep : ∀ u : Fin 3 → F, u ≠ 0 → LinearIndependent F ![u, a u] := by
    intro u hu
    exact (LinearIndependent.pair_iff' hu).2 fun t e => hu (eig t u e.symm)
  let W : (Fin 3 → F) → Submodule F (Fin 3 → F) := fun u => Submodule.span F {u, a u}
  have dim : ∀ u : Fin 3 → F, u ≠ 0 → Module.finrank F (W u) = 2 := by
    intro u hu
    have := finrank_span_eq_card (indep u hu)
    rw [show Set.range ![u, a u] = {u, a u} by
      simp [Matrix.range_cons, Set.pair_comm]] at this
    simpa [W] using this
  have inv : ∀ u v, v ∈ W u → a v ∈ W u := by
    intro u v hv
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hv
    rw [map_add, map_smul, map_smul, rel]
    refine Submodule.mem_span_pair.2 ⟨-y, x - y * ε, ?_⟩
    module
  have e0 : (Pi.single 0 1 : Fin 3 → F) ≠ 0 := by simp
  set u : Fin 3 → F := Pi.single 0 1 with hu
  have ne : W u ≠ ⊤ := fun c => by
    have := dim u e0
    rw [c, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨t, -, ht⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  have t0 : t ≠ 0 := fun c => ht (c ▸ zero_mem _)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (W u) (W t)
  rw [dim u e0, dim t t0] at sum
  have le : Module.finrank F (W u ⊔ W t : Submodule F (Fin 3 → F)) ≤ 3 :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
  have ne0 : W u ⊓ W t ≠ ⊥ := fun c => by
    rw [c, finrank_bot] at sum; omega
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne0
  have sub : W v ≤ W u ⊓ W t := by
    refine Submodule.span_le.2 ?_
    rintro x (rfl | rfl)
    · exact hv
    · exact ⟨inv _ _ hv.1, inv _ _ hv.2⟩
  have q1 : W v = W u := Submodule.eq_of_le_of_finrank_eq (sub.trans inf_le_left)
    (by rw [dim v v0, dim u e0])
  have q2 : W v = W t := Submodule.eq_of_le_of_finrank_eq (sub.trans inf_le_right)
    (by rw [dim v v0, dim t t0])
  exact ht (q1 ▸ q2 ▸ Submodule.subset_span (Set.mem_insert _ _))

end fifteen

/-- x.grp.linear.exceptional-isomorphisms.15.solution -/
theorem psl34_no_element_of_order_fifteen {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (h4 : Nat.card F = 4) (w : F) (hw : w^2 + w + 1 = 0) :
    (∀ g : PSL(3,F), orderOf g = 5 → ∃ A : SL(3,F),
      (QuotientGroup.mk A : PSL(3,F)) = g ∧ A.val^5 = 1 ∧
      ∃ ε : F, (ε = w ∨ ε = w^2) ∧
        (A.val - 1) * (A.val * A.val + ε • A.val + 1) = 0 ∧
        IsCompl (LinearMap.ker (Matrix.toLin' (A.val - 1)))
          (LinearMap.ker (Matrix.toLin' (A.val * A.val + ε • A.val + 1))) ∧
        Module.finrank F (LinearMap.ker (Matrix.toLin' (A.val - 1))) = 1 ∧
        Module.finrank F (LinearMap.ker (Matrix.toLin' (A.val * A.val + ε • A.val + 1))) = 2 ∧
        ∀ v ∈ LinearMap.ker (Matrix.toLin' (A.val * A.val + ε • A.val + 1)), ∀ t : F,
          A.val *ᵥ v = t • v → v = 0) ∧
    (∀ g h : PSL(3,F), orderOf g = 5 → Commute g h → h^3 = 1 → h = 1) ∧
    (∀ y : PSL(3,F), orderOf y ≠ 15) := by
  let := Fintype.ofFinite F
  have two : (2 : F) = 0 := by
    have := FiniteField.cast_card_eq_zero F
    rw [← Nat.card_eq_fintype_card, h4] at this
    have h : (2:F)^2 = 0 := by
      rw [← this]; norm_num
    exact eq_zero_of_pow_eq_zero h
  have cube : ∀ x : F, x ≠ 0 → x^3 = 1 := by
    intro x hx
    have := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [← Nat.card_eq_fintype_card, h4] at this
  have w0 : w ≠ 0 := fun c => by rw [c] at hw; simp at hw
  have w1 : w ≠ 1 := fun c => by
    rw [c] at hw
    exact one_ne_zero (α := F) (by linear_combination hw - two)
  have elems : ∀ x : F, x = 0 ∨ x = 1 ∨ x = w ∨ x = w^2 := by
    intro x
    by_cases hx : x = 0
    · exact Or.inl hx
    have h : (x - 1) * ((x - w) * (x - w^2)) = 0 := by
      have q : (x - w) * (x - w^2) = x^2 + x + 1 := by
        linear_combination (-x + w - 1) * hw
      rw [q]
      linear_combination cube x hx
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h)))
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.1 h)))
  have eps : ∀ ε : F, ε = w ∨ ε = w^2 →
      ε^2 + ε + 1 = 0 ∧ ε ≠ 0 ∧ ε ≠ 1 := by
    rintro ε (rfl | rfl)
    · exact ⟨hw, w0, w1⟩
    · refine ⟨by linear_combination (w^2 - w + 1) * hw, pow_ne_zero _ w0, fun c => ?_⟩
      exact w1 (by linear_combination cube w w0 - w * c)
  have nr : ∀ ε : F, ε = w ∨ ε = w^2 → ∀ t : F, t * t + ε * t + 1 ≠ 0 := by
    intro ε he t c
    obtain ⟨hq, e0, e1⟩ := eps ε he
    by_cases t0 : t = 0
    · rw [t0] at c; simp at c
    by_cases t1 : t = 1
    · rw [t1] at c
      exact e0 (by linear_combination c - two)
    have tq : t^2 + t + 1 = 0 := by
      have : (t - 1) * (t^2 + t + 1) = 0 := by linear_combination cube t t0
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 t1)
    have : (ε - 1) * t = 0 := by linear_combination c - tq
    rcases mul_eq_zero.1 this with h | h
    · exact e1 (sub_eq_zero.1 h)
    · exact t0 h
  -- centre of SL₃
  have central : ∀ Z : SL(3,F), Z ∈ Subgroup.center SL(3,F) ↔
      ∃ c : F, c^3 = 1 ∧ Z.val = c • (1 : Matrix (Fin 3) (Fin 3) F) := by
    intro Z
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    simp only [Fintype.card_fin]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, by rw [← h, Matrix.smul_one_eq_diagonal]; rfl⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, by rw [h, Matrix.smul_one_eq_diagonal]; rfl⟩
  have partA : ∀ g : PSL(3,F), orderOf g = 5 → ∃ A : SL(3,F),
      (QuotientGroup.mk A : PSL(3,F)) = g ∧ A.val^5 = 1 ∧ A ≠ 1 ∧
      ∃ ε : F, (ε = w ∨ ε = w^2) ∧
        (A.val - 1) * (A.val * A.val + ε • A.val + 1) = 0 ∧
        IsCompl (LinearMap.ker (Matrix.toLin' (A.val - 1)))
          (LinearMap.ker (Matrix.toLin' (A.val * A.val + ε • A.val + 1))) ∧
        Module.finrank F (LinearMap.ker (Matrix.toLin' (A.val - 1))) = 1 ∧
        Module.finrank F (LinearMap.ker (Matrix.toLin' (A.val * A.val + ε • A.val + 1))) = 2 ∧
        ∀ v ∈ LinearMap.ker (Matrix.toLin' (A.val * A.val + ε • A.val + 1)), ∀ t : F,
          A.val *ᵥ v = t • v → v = 0 := by
    intro g hg
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective g
    have h5 : B^5 ∈ Subgroup.center SL(3,F) := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hg]
      exact pow_orderOf_eq_one _
    obtain ⟨c, hc, hB⟩ := (central _).1 h5
    rw [Matrix.SpecialLinearGroup.coe_pow] at hB
    let A : SL(3,F) := ⟨c • B.val, by
      rw [Matrix.det_smul, Fintype.card_fin, hc, B.prop, one_mul]⟩
    have A5 : A.val^5 = 1 := by
      change (c • B.val)^5 = 1
      rw [smul_pow, hB, smul_smul, ← pow_succ,
        show c^(5+1) = (c^3)^2 by ring, hc, one_pow, one_smul]
    have mkA : (QuotientGroup.mk A : PSL(3,F)) = QuotientGroup.mk B := by
      rw [eq_comm, QuotientGroup.eq, central]
      refine ⟨c, hc, ?_⟩
      have : A = B * (B⁻¹ * A) := by group
      have h2 : B.val * (B⁻¹ * A).val = c • B.val := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, ← this]
      have h3 := congrArg (fun N => (B⁻¹ : SL(3,F)).val * N) h2
      simp only [← mul_assoc, Matrix.mul_smul] at h3
      rw [← Matrix.SpecialLinearGroup.coe_mul B⁻¹ B, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul] at h3
      exact h3
    have A1 : A ≠ 1 := by
      intro c1
      rw [c1] at mkA
      rw [← mkA, QuotientGroup.mk_one, orderOf_one] at hg
      omega
    have M1 : A.val ≠ 1 := fun c1 => A1 (Subtype.ext c1)
    refine ⟨A, mkA, A5, A1, ?_⟩
    set M := A.val with hM
    let q : F → Matrix (Fin 3) (Fin 3) F := fun ε => M * M + ε • M + 1
    have www : w^3 = 1 := cube w w0
    have s1 : w + w^2 = 1 := by linear_combination hw - two
    have prod : (M - 1) * q w * q (w^2) = 0 := by
      have key : (Polynomial.X - 1) * (Polynomial.X * Polynomial.X + Polynomial.C w * Polynomial.X + 1)
          * (Polynomial.X * Polynomial.X + Polynomial.C (w^2) * Polynomial.X + 1)
          = (Polynomial.X^5 - 1 : Polynomial F) := by
        have c1 : (Polynomial.C w : Polynomial F) + Polynomial.C (w^2) = 1 := by
          rw [← map_add, s1, map_one]
        have c2 : (Polynomial.C w : Polynomial F) * Polynomial.C (w^2) = 1 := by
          rw [← map_mul, ← pow_succ', www, map_one]
        have c3 : (2 : Polynomial F) = 0 := by
          rw [← map_ofNat Polynomial.C 2, two, map_zero]
        have q4 : (Polynomial.X * Polynomial.X + Polynomial.C w * Polynomial.X + 1)
            * (Polynomial.X * Polynomial.X + Polynomial.C (w^2) * Polynomial.X + 1)
            = (Polynomial.X^4 + Polynomial.X^3 + Polynomial.X^2 + Polynomial.X + 1 : Polynomial F) := by
          linear_combination (Polynomial.X^3 + Polynomial.X) * c1 + Polynomial.X^2 * c2
            + Polynomial.X^2 * c3
        rw [mul_assoc, q4]; ring
      have := congrArg (Polynomial.aeval M) key
      simpa [q, Algebra.smul_def, A5] using this
    have comm : ∀ ε, Commute M (q ε) := fun ε =>
      (((Commute.refl M).mul_right (Commute.refl M)).add_right
        ((Commute.refl M).smul_right ε)).add_right (Commute.one_right M)
    have qq : Commute (q w) (q (w^2)) :=
      ((((comm (w^2)).mul_left (comm (w^2))).add_left ((comm (w^2)).smul_left w)).add_left
        (Commute.one_left _))
    set a := Matrix.toLin' M with ha
    let K : F → Submodule F (Fin 3 → F) := fun ε => LinearMap.ker (Matrix.toLin' (q ε))
    let L : Submodule F (Fin 3 → F) := LinearMap.ker (Matrix.toLin' (M - 1))
    have memK : ∀ ε v, v ∈ K ε ↔ q ε *ᵥ v = 0 := fun ε v => by
      simp [K, Matrix.toLin'_apply]
    have memL : ∀ v, v ∈ L ↔ M *ᵥ v = v := fun v => by
      simp [L, Matrix.toLin'_apply, Matrix.sub_mulVec, sub_eq_zero]
    have qv : ∀ ε v (t : F), M *ᵥ v = t • v → q ε *ᵥ v = (t * t + ε * t + 1) • v := by
      intro ε v t h
      simp only [q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        h, Matrix.mulVec_smul, smul_smul]
      module
    have noeig : ∀ ε, ε = w ∨ ε = w^2 → ∀ v ∈ K ε, ∀ t : F, M *ᵥ v = t • v → v = 0 := by
      intro ε he v hv t h
      rw [memK, qv ε v t h] at hv
      exact (smul_eq_zero.1 hv).resolve_left (nr ε he t)
    have stab : ∀ ε v, v ∈ K ε → M *ᵥ v ∈ K ε := by
      intro ε v hv
      rw [memK] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← (comm ε).eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have big : ∀ ε, ε = w ∨ ε = w^2 → K ε ≠ ⊥ → 2 ≤ Module.finrank F (K ε) := by
      intro ε he ne
      obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
      have li : LinearIndependent F ![v, M *ᵥ v] :=
        (LinearIndependent.pair_iff' v0).2 fun t e => v0 (noeig ε he v hv t e.symm)
      have le : Submodule.span F (Set.range ![v, M *ᵥ v]) ≤ K ε := by
        rw [Submodule.span_le]
        rintro x ⟨i, rfl⟩
        fin_cases i
        · exact hv
        · exact stab ε v hv
      have := Submodule.finrank_mono le
      rwa [finrank_span_eq_card li, Fintype.card_fin] at this
    have dis : K w ⊓ K (w^2) = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨h1, h2⟩
      rw [SetLike.mem_coe, memK] at h1 h2
      have d : q w - q (w^2) = M := by
        have : q w - q (w^2) = (w - w^2) • M := by simp only [q]; module
        rw [this, show w - w^2 = 1 by linear_combination s1 - w^2 * two, one_smul]
      have Mv : M *ᵥ v = 0 := by
        rw [← d, Matrix.sub_mulVec, h1, h2, sub_zero]
      have := qv w v 0 (by rw [Mv, zero_smul])
      rw [h1] at this
      simpa using this.symm
    have one_zero : K w = ⊥ ∨ K (w^2) = ⊥ := by
      by_contra c
      rw [not_or] at c
      have b1 := big w (Or.inl rfl) c.1
      have b2 := big (w^2) (Or.inr rfl) c.2
      have sum := Submodule.finrank_sup_add_finrank_inf_eq (K w) (K (w^2))
      rw [dis, finrank_bot] at sum
      have le : Module.finrank F (K w ⊔ K (w^2) : Submodule F (Fin 3 → F)) ≤ 3 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
      omega
    have inj0 : ∀ ε, K ε = ⊥ → ∀ N : Matrix (Fin 3) (Fin 3) F, q ε * N = 0 → N = 0 := by
      intro ε h N hN
      apply Matrix.toLin'.injective
      rw [map_zero]
      refine LinearMap.ext fun v => ?_
      have : N *ᵥ v ∈ K ε := by
        rw [memK, Matrix.mulVec_mulVec, hN, Matrix.zero_mulVec]
      rw [h, Submodule.mem_bot] at this
      simpa [Matrix.toLin'_apply] using this
    have found : ∃ ε : F, (ε = w ∨ ε = w^2) ∧ (M - 1) * q ε = 0 := by
      have c1 : ∀ ε, Commute (M - 1) (q ε) := fun ε => (comm ε).sub_left (Commute.one_left _)
      rcases one_zero with h | h
      · refine ⟨w^2, Or.inr rfl, inj0 w h _ ?_⟩
        rw [← mul_assoc, ← (c1 w).eq]; exact prod
      · refine ⟨w, Or.inl rfl, inj0 (w^2) h _ ?_⟩
        rw [← mul_assoc, ← (c1 (w^2)).eq, mul_assoc, ← qq.eq, ← mul_assoc]; exact prod
    obtain ⟨ε, he, hz⟩ := found
    obtain ⟨hq, e0, e1⟩ := eps ε he
    have two' : (2 : Matrix (Fin 3) (Fin 3) F) = 0 := by
      have : (2 : Matrix (Fin 3) (Fin 3) F) = (2 : F) • 1 := by
        rw [two_smul, one_add_one_eq_two]
      rw [this, two, zero_smul]
    have compl : IsCompl L (K ε) := by
      refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
      · rw [eq_bot_iff]
        rintro v ⟨h1, h2⟩
        rw [SetLike.mem_coe] at h1 h2
        rw [memL] at h1
        rw [memK, qv ε v 1 (by rw [h1, one_smul]),
          show (1 * 1 + ε * 1 + 1 : F) = ε by linear_combination two] at h2
        exact (smul_eq_zero.1 h2).resolve_left e0
      · rw [eq_top_iff]
        intro v _
        have m1 : q ε *ᵥ v ∈ L := by
          rw [memL, ← sub_eq_zero]
          have : (M - 1) *ᵥ (q ε *ᵥ v) = 0 := by
            rw [Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec]
          simpa [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul] using this
        have m2 : ((M + 1) * (M + (1 + ε) • (1 : Matrix (Fin 3) (Fin 3) F))) *ᵥ v ∈ K ε := by
          rw [memK, Matrix.mulVec_mulVec]
          have e : M + 1 = M - 1 := by
            rw [sub_eq_add_neg]
            congr 1
            exact eq_neg_of_add_eq_zero_left (by rw [one_add_one_eq_two, two'])
          have c2 : Commute (M - 1) (q ε) := (comm ε).sub_left (Commute.one_left _)
          rw [← mul_assoc, e, ← c2.eq, hz, zero_mul, Matrix.zero_mulVec]
        have sum : q ε + (M + 1) * (M + (1 + ε) • (1 : Matrix (Fin 3) (Fin 3) F)) = ε • 1 := by
          have e : q ε + (M + 1) * (M + (1 + ε) • (1 : Matrix (Fin 3) (Fin 3) F)) =
              (2 : F) • (M * M + ε • M + M + 1) + ε • 1 := by
            simp only [q, add_mul, mul_add, one_mul, mul_one, Matrix.mul_smul]
            module
          rw [e, two, zero_smul, zero_add]
        have : ε • v ∈ L ⊔ K ε := by
          have h := Submodule.add_mem_sup m1 m2
          rwa [← Matrix.add_mulVec, sum, Matrix.smul_mulVec, Matrix.one_mulVec] at h
        have := Submodule.smul_mem _ ε⁻¹ this
        rwa [inv_smul_smul₀ e0] at this
    have sum := Submodule.finrank_add_eq_of_isCompl compl
    rw [Module.finrank_fin_fun] at sum
    have Kne : K ε ≠ ⊥ := by
      intro c
      have : L = ⊤ := by
        have := compl.sup_eq_top
        rwa [c, sup_bot_eq] at this
      refine M1 (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      have hv : v ∈ L := this ▸ Submodule.mem_top
      rw [memL] at hv
      simpa [Matrix.toLin'_apply] using hv
    have two_le := big ε he Kne
    have Kntop : Module.finrank F (K ε) ≠ 3 := by
      intro c
      have top : K ε = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [c, Module.finrank_fin_fun])
      have z : q ε = 0 := by
        apply Matrix.toLin'.injective
        rw [map_zero]
        exact LinearMap.ker_eq_top.1 top
      exact no_quadratic M ε z (nr ε he)
    have le : Module.finrank F (K ε) ≤ 3 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    have dK : Module.finrank F (K ε) = 2 := by omega
    have dL : Module.finrank F L = 1 := by omega
    exact ⟨ε, he, hz, compl, dL, dK, fun v hv t h => noeig ε he v hv t h⟩
  have partC : ∀ g h : PSL(3,F), orderOf g = 5 → Commute g h → h^3 = 1 → h = 1 := by
    intro g h hg gh h3
    obtain ⟨A, rfl, -, -, ε, he, hz, compl, dL, dK, noeig⟩ := partA g hg
    obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective h
    obtain ⟨hq, e0, e1⟩ := eps ε he
    set M := A.val with hM
    set N := B.val with hN
    set L := LinearMap.ker (Matrix.toLin' (M - 1)) with hL
    set P := LinearMap.ker (Matrix.toLin' (M * M + ε • M + 1)) with hP
    have memL : ∀ v, v ∈ L ↔ M *ᵥ v = v := fun v => by
      simp [L, Matrix.toLin'_apply, Matrix.sub_mulVec, sub_eq_zero]
    have memP : ∀ v, v ∈ P ↔ M *ᵥ (M *ᵥ v) = ε • (M *ᵥ v) + v := fun v => by
      have neg : ∀ x : Fin 3 → F, -x = x := fun x => by
        rw [neg_eq_iff_add_eq_zero, ← two_smul F, two, zero_smul]
      simp only [P, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      rw [add_assoc, add_eq_zero_iff_eq_neg, neg]
    have Binj : ∀ v, N *ᵥ v = 0 → v = 0 := by
      intro v hv
      have := congrArg (fun x => (B⁻¹ : SL(3,F)).val *ᵥ x) hv
      simpa only [Matrix.mulVec_mulVec, hN, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] using this
    -- commuting in PSL means commuting up to a scalar
    have scal : ∃ c : F, N * M = c • (M * N) := by
      have h1 : (A * B)⁻¹ * (B * A) ∈ Subgroup.center SL(3,F) := by
        rw [← QuotientGroup.eq]; exact gh.eq
      obtain ⟨c, -, hc⟩ := (central _).1 h1
      refine ⟨c, ?_⟩
      have e : B * A = (A * B) * ((A * B)⁻¹ * (B * A)) := by group
      have := congrArg Subtype.val e
      rwa [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul (A * B), hc,
        Matrix.mul_smul, mul_one, Matrix.SpecialLinearGroup.coe_mul] at this
    obtain ⟨c, hc⟩ := scal
    have Lne : L ≠ ⊥ := fun c => by rw [c, finrank_bot] at dL; omega
    obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Lne
    have Mv := (memL v).1 hv
    have Bv0 : N *ᵥ v ≠ 0 := fun c => v0 (Binj v c)
    have e : N *ᵥ v = c • (M *ᵥ (N *ᵥ v)) := by
      conv_lhs => rw [← Mv]
      rw [Matrix.mulVec_mulVec, hc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have c0 : c ≠ 0 := fun z => Bv0 (by rw [e, z, zero_smul])
    have eig : M *ᵥ (N *ᵥ v) = c⁻¹ • (N *ᵥ v) := by
      conv_rhs => rw [e]
      rw [inv_smul_smul₀ c0]
    have c1 : c = 1 := by
      have z := congrArg (fun X : Matrix (Fin 3) (Fin 3) F => X *ᵥ (N *ᵥ v)) hz
      have qx : (M * M + ε • M + 1) *ᵥ (N *ᵥ v) = (c⁻¹ * c⁻¹ + ε * c⁻¹ + 1) • (N *ᵥ v) := by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec _ M M, eig, Matrix.mulVec_smul, smul_smul]
        module
      have : (c⁻¹ * c⁻¹ + ε * c⁻¹ + 1) • ((c⁻¹ - 1) • (N *ᵥ v)) = 0 := by
        simp only [← Matrix.mulVec_mulVec _ (M - 1), qx, Matrix.zero_mulVec, Matrix.mulVec_smul,
          Matrix.sub_mulVec _ (M), Matrix.one_mulVec, eig] at z
        rw [sub_smul, one_smul, ← eig]; rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at z
      have := (smul_eq_zero.1 this).resolve_left (nr ε he _)
      have := (smul_eq_zero.1 this).resolve_right Bv0
      exact inv_eq_one.1 (sub_eq_zero.1 this)
    have comm : N * M = M * N := by rw [hc, c1, one_smul]
    have comm' : ∀ x, N *ᵥ (M *ᵥ x) = M *ᵥ (N *ᵥ x) := fun x => by
      rw [Matrix.mulVec_mulVec, comm, ← Matrix.mulVec_mulVec]
    -- B on the line
    have NvL : N *ᵥ v ∈ L := by rw [memL, ← comm', Mv]
    have line : ∃ l : F, N *ᵥ v = l • v := by
      have : Submodule.span F {v} = L :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
          (by rw [finrank_span_singleton v0, dL])
      rw [← this, Submodule.mem_span_singleton] at NvL
      obtain ⟨l, hl⟩ := NvL
      exact ⟨l, hl.symm⟩
    obtain ⟨l, hl⟩ := line
    have l0 : l ≠ 0 := fun z => Bv0 (by rw [hl, z, zero_smul])
    -- B on the plane
    have Pne : P ≠ ⊥ := fun c => by rw [c, finrank_bot] at dK; omega
    obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Pne
    have Mu := (memP u).1 hu
    have li : LinearIndependent F ![u, M *ᵥ u] :=
      (LinearIndependent.pair_iff' u0).2 fun t e => u0 (noeig u hu t e.symm)
    have MuP : M *ᵥ u ∈ P := by
      rw [memP]
      conv_lhs => rw [Mu]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have BuP : N *ᵥ u ∈ P := by
      rw [memP, ← comm', ← comm', Mu, Matrix.mulVec_add, Matrix.mulVec_smul]
    have span : Submodule.span F {u, M *ᵥ u} = P := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
      · rintro x (rfl | rfl)
        · exact hu
        · exact MuP
      · rw [dK]
        have := finrank_span_eq_card li
        rw [show Set.range ![u, M *ᵥ u] = {u, M *ᵥ u} by
          simp [Matrix.range_cons, Set.pair_comm]] at this
        simpa using this
    rw [← span] at BuP
    obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.1 BuP
    have Bu : N *ᵥ u = α • u + β • (M *ᵥ u) := hab.symm
    have BMu : N *ᵥ (M *ᵥ u) = β • u + (α + β * ε) • (M *ᵥ u) := by
      rw [comm', Bu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Mu]
      module
    -- B³ is the identity
    have B3 : ∃ c' : F, c'^3 = 1 ∧ N^3 = c' • 1 := by
      have : B^3 ∈ Subgroup.center SL(3,F) := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, h3]
      obtain ⟨c', hc', h'⟩ := (central _).1 this
      exact ⟨c', hc', by rwa [Matrix.SpecialLinearGroup.coe_pow] at h'⟩
    obtain ⟨c', hc', hB⟩ := B3
    have cube_v : ∀ x, (N^3) *ᵥ x = N *ᵥ (N *ᵥ (N *ᵥ x)) := fun x => by
      simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec]
    have c'1 : c' = 1 := by
      have := cube_v v
      rw [hB, Matrix.smul_mulVec, Matrix.one_mulVec, hl, Matrix.mulVec_smul, hl,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hl, smul_smul, smul_smul] at this
      have := smul_left_injective F v0 this
      rw [this, show l * l * l = l^3 by ring]
      exact cube l l0
    have eqs : α^3 + α * β^2 + β^3 * ε = 1 ∧ α^2 * β + β^3 + β^2 * ε * α + β^3 * ε^2 = 0 := by
      have := cube_v u
      rw [hB, c'1, one_smul, Matrix.one_mulVec] at this
      simp only [Bu, BMu, Matrix.mulVec_add, Matrix.mulVec_smul] at this
      have z : (α^3 + α * β^2 + β^3 * ε - 1) • u +
          (α^2 * β + β^3 + β^2 * ε * α + β^3 * ε^2) • (M *ᵥ u)
          + (2 * α^2 * β + 2 * α * β^2 * ε) • (M *ᵥ u) + (2 * α * β^2) • u = 0 := by
        rw [eq_comm, ← sub_eq_zero] at this
        rw [← this]
        module
      simp only [two, zero_mul, zero_smul, add_zero] at z
      obtain ⟨z1, z2⟩ := LinearIndependent.pair_iff.1 li _ _ z
      exact ⟨sub_eq_zero.1 z1, z2⟩
    have b0 : β = 0 := by
      by_contra b0
      obtain ⟨e1', e2'⟩ := eqs
      have : (α / β)^2 + ε * (α / β) + 1 + ε^2 = 0 := by
        have : β^3 * ((α / β)^2 + ε * (α / β) + 1 + ε^2) = 0 := by
          rw [← e2']; field_simp; ring
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ b0)
      generalize α / β = t at this
      have ht := elems t
      have www : w^3 = 1 := cube w w0
      rcases he with rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;> grind
    have a3 : α^3 = 1 := by
      have := eqs.1
      rw [b0] at this
      simpa using this
    have Buα : N *ᵥ u = α • u := by rw [Bu, b0, zero_smul, add_zero]
    have BMuα : N *ᵥ (M *ᵥ u) = α • (M *ᵥ u) := by
      rw [BMu, b0, zero_smul, zero_add, zero_mul, add_zero]
    have li3 : LinearIndependent F ![v, u, M *ᵥ u] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hg
      have inL : g 0 • v ∈ L := L.smul_mem _ hv
      have inP : g 0 • v ∈ P := by
        have : g 0 • v = -(g 1 • u + g 2 • (M *ᵥ u)) := by
          rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hg
        rw [this]
        exact P.neg_mem (P.add_mem (P.smul_mem _ hu) (P.smul_mem _ MuP))
      have z : g 0 • v = 0 := Submodule.disjoint_def.1 compl.disjoint _ inL inP
      have g0 := (smul_eq_zero.1 z).resolve_right v0
      rw [z, zero_add] at hg
      obtain ⟨g1, g2⟩ := LinearIndependent.pair_iff.1 li _ _ hg
      intro i
      fin_cases i
      exacts [g0, g1, g2]
    let bs : Module.Basis (Fin 3) F (Fin 3 → F) :=
      basisOfLinearIndependentOfCardEqFinrank li3 (by simp)
    have bsv : ∀ i, bs i = ![v, u, M *ᵥ u] i := fun i => by
      simp [bs]
    let d : Fin 3 → F := ![l, α, α]
    have act : ∀ i, Matrix.toLin' N (bs i) = d i • bs i := by
      intro i
      rw [Matrix.toLin'_apply, bsv]
      fin_cases i
      exacts [hl, Buα, BMuα]
    have det : l * α * α = 1 := by
      have mat : LinearMap.toMatrix bs bs (Matrix.toLin' N) = Matrix.diagonal d := by
        ext i j
        rw [LinearMap.toMatrix_apply, act, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
        by_cases ij : i = j
        · subst ij; simp
        · rw [if_neg ij, Finsupp.smul_apply, Finsupp.single_eq_of_ne ij, smul_zero]
      have := LinearMap.det_toMatrix bs (Matrix.toLin' N)
      rw [mat, Matrix.det_diagonal, LinearMap.det_toLin', hN, B.prop, Fin.prod_univ_three] at this
      exact this
    have lα : l = α := by
      calc l = l * α^3 := by rw [a3, mul_one]
        _ = (l * α * α) * α := by ring
        _ = α := by rw [det, one_mul]
    have NI : N = α • 1 := by
      apply Matrix.toLin'.injective
      refine bs.ext fun i => ?_
      rw [act, map_smul, Matrix.toLin'_one, LinearMap.smul_apply, LinearMap.id_apply]
      congr 1
      fin_cases i
      exacts [lα, rfl, rfl]
    rw [QuotientGroup.eq_one_iff, central]
    exact ⟨α, a3, NI⟩
  refine ⟨fun g hg => ?_, partC, fun y hy => ?_⟩
  · obtain ⟨A, h1, h2, -, h3⟩ := partA g hg
    exact ⟨A, h1, h2, h3⟩
  · have g5 : orderOf (y^3) = 5 := by rw [orderOf_pow, hy]; decide
    have h3 : orderOf (y^5) = 3 := by rw [orderOf_pow, hy]; decide
    have := partC (y^3) (y^5) g5 (Commute.pow_pow_self y 3 5) (by
      have := pow_orderOf_eq_one (y^5)
      rwa [h3] at this)
    rw [this, orderOf_one] at h3
    omega



/-! ### GL and SL 1 to 4 -/

/-- x.grp.linear.gl-and-sl.01.solution -/
theorem diagonal_matrices (n : ℕ) (hn : 1 ≤ n) :
    (∃ D : AddSubgroup (Matrix (Fin n) (Fin n) ℝ), (∀ A, A ∈ D ↔ A.IsDiag) ∧
      ∃ f : D ≃+ (Fin n → ℝ), ∀ A i, f A i = A.val i i) ∧
    ((∀ a b : Fin n → ℝ, diagonal a * diagonal b = diagonal (a * b)) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℝ, A.IsDiag → B.IsDiag →
        (A * B).IsDiag ∧ A * B = B * A) ∧
      (1 : Matrix (Fin n) (Fin n) ℝ).IsDiag ∧
      (∀ d : Fin n → ℝ, (∃ i, d i = 0) → (diagonal d).det = 0 ∧ ¬ IsUnit (diagonal d)) ∧
      (0 : Matrix (Fin n) (Fin n) ℝ).IsDiag ∧
      (∀ B : Matrix (Fin n) (Fin n) ℝ, 0 * B ≠ 1)) ∧
    (∀ d : Fin n → ℝ, (IsUnit (diagonal d) ↔ ∀ i, d i ≠ 0) ∧
      ((∀ i, d i ≠ 0) → diagonal d * diagonal (fun i => (d i)⁻¹) = 1 ∧
        diagonal (fun i => (d i)⁻¹) * diagonal d = 1)) ∧
    (∃ T : Subgroup (GL (Fin n) ℝ), (∀ g, g ∈ T ↔ (g : Matrix (Fin n) (Fin n) ℝ).IsDiag) ∧
      (∀ x y : T, x * y = y * x) ∧
      ∃ f : T ≃* (Fin n → ℝˣ), ∀ g i, (f g i : ℝ) = g.val.val i i) := by
  have dm : ∀ a b : Fin n → ℝ, diagonal a * diagonal b = diagonal (a * b) := fun a b =>
    diagonal_mul_diagonal a b
  have unit : ∀ d : Fin n → ℝ, IsUnit (diagonal d) ↔ ∀ i, d i ≠ 0 := by
    intro d
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    simp
  refine ⟨?_, ⟨dm, ?_, isDiag_one, ?_, isDiag_zero, ?_⟩, ?_, ?_⟩
  · let D : AddSubgroup (Matrix (Fin n) (Fin n) ℝ) :=
      { carrier := {A | A.IsDiag}
        add_mem' := fun a b => a.add b
        zero_mem' := isDiag_zero
        neg_mem' := fun a => a.neg }
    refine ⟨D, fun A => Iff.rfl, ?_⟩
    exact ⟨{ toFun := fun A i => A.val i i
             invFun := fun d => ⟨diagonal d, isDiag_diagonal d⟩
             left_inv := fun A => Subtype.ext (IsDiag.diagonal_diag A.2)
             right_inv := fun d => funext fun i => diagonal_apply_eq d i
             map_add' := fun _ _ => rfl }, fun A i => rfl⟩
  · intro A B hA hB
    rw [← hA.diagonal_diag, ← hB.diagonal_diag, dm, dm, mul_comm (diag B)]
    exact ⟨isDiag_diagonal _, rfl⟩
  · rintro d ⟨i, hi⟩
    refine ⟨?_, fun h => (unit d).1 h i hi⟩
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · intro B h
    rw [zero_mul] at h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact zero_ne_one h
  · intro d
    refine ⟨unit d, fun h => ⟨?_, ?_⟩⟩
    · rw [dm, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (h i)
    · rw [dm, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (h i)
  · let φ : (Fin n → ℝˣ) →* GL (Fin n) ℝ :=
      (Units.map (diagonalRingHom (Fin n) ℝ).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom
    have val : ∀ d, (φ d).val = diagonal (fun i => (d i : ℝ)) := fun d => rfl
    have inj : Function.Injective φ := by
      intro a b h
      funext i
      have := congrArg (fun g : GL (Fin n) ℝ => g.val i i) h
      simp only [val, diagonal_apply_eq] at this
      exact Units.ext this
    have range : ∀ g, g ∈ φ.range ↔ (g : Matrix (Fin n) (Fin n) ℝ).IsDiag := by
      intro g
      constructor
      · rintro ⟨d, rfl⟩
        exact isDiag_diagonal _
      · intro h
        have e := h.diagonal_diag
        have u : IsUnit (diagonal (diag g.val)) := by rw [e]; exact g.isUnit
        rw [unit] at u
        refine ⟨fun i => Units.mk0 _ (u i), Units.ext ?_⟩
        rw [val]
        exact e
    let f := MonoidHom.ofInjective inj
    refine ⟨φ.range, range, ?_, f.symm, ?_⟩
    · intro x y
      apply f.symm.injective
      rw [map_mul, map_mul, mul_comm]
    · intro g i
      have := f.apply_symm_apply g
      have := congrArg (fun z : φ.range => z.val.val i i) this
      change (φ (f.symm g)).val i i = _ at this
      rwa [val, diagonal_apply_eq] at this

def Low {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j, i < j → A i j = 0
def Up {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j, j < i → A i j = 0

lemma up_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : Up A) (hB : Up B) :
    Up (A * B) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  constructor
  · intro i j h
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with c | c
    · rw [hA i k c, zero_mul]
    · rw [hB k j (lt_of_lt_of_le h c), mul_zero]
  · intro i
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ ne => ?_) (by simp)
    rcases lt_or_gt_of_ne ne with c | c
    · rw [hA i k c, zero_mul]
    · rw [hB k i c, mul_zero]

lemma low_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : Low A) (hB : Low B) :
    Low (A * B) ∧ ∀ i, (A * B) i i = A i i * B i i := by
  have h := up_mul (A := Bᵀ) (B := Aᵀ) (fun i j c => hB j i c) (fun i j c => hA j i c)
  rw [← Matrix.transpose_mul] at h
  exact ⟨fun i j c => h.1 j i c, fun i => (h.2 i).trans (mul_comm _ _)⟩

lemma low_one {n : ℕ} : Low (1 : Matrix (Fin n) (Fin n) ℝ) := fun _ _ h => one_apply_ne h.ne
lemma up_one {n : ℕ} : Up (1 : Matrix (Fin n) (Fin n) ℝ) := fun _ _ h => one_apply_ne h.ne'

lemma up_inv {n : ℕ} (g : GL (Fin n) ℝ) (h : Up g.val) : Up (g⁻¹).val := by
  have : Invertible g.val := g.isUnit.invertible
  have t : BlockTriangular g.val id := fun i j c => h i j c
  have := blockTriangular_inv_of_blockTriangular t
  intro i j c
  rw [Matrix.coe_units_inv]
  exact this c

lemma low_inv {n : ℕ} (g : GL (Fin n) ℝ) (h : Low g.val) : Low (g⁻¹).val := by
  have : Invertible g.val := g.isUnit.invertible
  have t : BlockTriangular g.val OrderDual.toDual := fun i j c => h i j c
  have := blockTriangular_inv_of_blockTriangular t
  intro i j c
  rw [Matrix.coe_units_inv]
  exact this c

def Bplus (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | Up g.val}
  mul_mem' a b := (up_mul a b).1
  one_mem' := up_one
  inv_mem' a := up_inv _ a

def Bminus (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | Low g.val}
  mul_mem' a b := (low_mul a b).1
  one_mem' := low_one
  inv_mem' a := low_inv _ a

/-- x.grp.linear.gl-and-sl.02.solution -/
theorem lower_triangular_matrices (n : ℕ) (hn : 2 ≤ n) :
    -- (a)
    (∃ L : AddSubgroup (Matrix (Fin n) (Fin n) ℝ), (∀ A, A ∈ L ↔ Low A) ∧
      Nonempty (L ≃+ (Fin (n*(n+1)/2) → ℝ))) ∧
    -- (b)
    ((∀ A B : Matrix (Fin n) (Fin n) ℝ, Low A → Low B → Low (A * B)) ∧
      Low (1 : Matrix (Fin n) (Fin n) ℝ) ∧ Low (0 : Matrix (Fin n) (Fin n) ℝ) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℝ, 0 * B ≠ 1) ∧
    -- (c)
    (∃ G B : Subgroup (GL (Fin n) ℝ), (∀ g, g ∈ G ↔ Low g.val) ∧ (∀ g, g ∈ B ↔ Up g.val) ∧
      G ≠ B ∧ (∀ g, g ∈ G ⊓ B ↔ g.val.IsDiag) ∧
      (∃ w : GL (Fin n) ℝ, w * w = 1 ∧ (∀ i j, w.val i j = if i = j.rev then 1 else 0) ∧
        (∀ (A : Matrix (Fin n) (Fin n) ℝ) i j,
          (w.val * A * (w⁻¹).val) i j = A i.rev j.rev) ∧
        G.map (MulAut.conj w).toMonoidHom = B ∧
        ∃ φ : G ≃* B, ∀ g : G, (φ g).val = w * g.val * w⁻¹) ∧
      (∃ δ : G →* (Fin n → ℝˣ), Function.Surjective δ ∧ (∀ g i, (δ g i : ℝ) = g.val.val i i) ∧
        ∀ g, g ∈ δ.ker ↔ ∀ i, g.val.val i i = 1) ∧
      (∃ ψ : G ≃* B, (∀ g : G, (ψ g).val.val = (g.val.val⁻¹)ᵀ) ∧
        ¬ ∃ P : GL (Fin n) ℝ, ∀ g : G, (ψ g).val = P * g.val * P⁻¹)) := by
  refine ⟨?_, ⟨fun A B a b => (low_mul a b).1, low_one, fun _ _ _ => rfl, fun B h => ?_⟩, ?_⟩
  · let L : AddSubgroup (Matrix (Fin n) (Fin n) ℝ) :=
      { carrier := {A | Low A}
        add_mem' := fun a b i j c => by rw [Matrix.add_apply, a i j c, b i j c, add_zero]
        zero_mem' := fun _ _ _ => rfl
        neg_mem' := fun a i j c => by rw [Matrix.neg_apply, a i j c, neg_zero] }
    refine ⟨L, fun A => Iff.rfl, ?_⟩
    let I := {p : Fin n × Fin n // p.2 ≤ p.1}
    let f : L ≃+ (I → ℝ) :=
      { toFun := fun A p => A.val p.val.1 p.val.2
        invFun := fun v => ⟨Matrix.of fun i j => if h : j ≤ i then v ⟨(i,j), h⟩ else 0,
          fun i j c => dif_neg (not_le.2 c)⟩
        left_inv := fun A => by
          apply Subtype.ext
          ext i j
          change (if h : j ≤ i then A.val i j else 0) = A.val i j
          split
          · rfl
          · exact (A.2 i j (not_le.1 ‹_›)).symm
        right_inv := fun v => by
          funext p
          exact dif_pos p.2
        map_add' := fun _ _ => rfl }
    have card : Fintype.card I = n*(n+1)/2 := by
      let e : I ≃ Σ i : Fin n, Fin (i.val+1) :=
        { toFun := fun p => ⟨p.val.1, ⟨p.val.2.val, Nat.lt_succ_of_le p.2⟩⟩
          invFun := fun s => ⟨(s.1, ⟨s.2.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.2.isLt) s.1.isLt⟩),
            Nat.le_of_lt_succ s.2.isLt⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun i => i+1) n]
      have h := Finset.sum_range_id_mul_two (n+1)
      rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel, mul_comm (n+1)] at h
      omega
    exact ⟨f.trans (AddEquiv.arrowCongr (Fintype.equivFinOfCardEq card) (AddEquiv.refl ℝ))⟩
  · rw [zero_mul] at h
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact zero_ne_one h
  · let w : GL (Fin n) ℝ := ⟨Fin.revPerm.permMatrix ℝ, Fin.revPerm.permMatrix ℝ,
      by
        rw [PEquiv.toMatrix_toPEquiv_mul]
        ext i j
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply],
      by
        rw [PEquiv.toMatrix_toPEquiv_mul]
        ext i j
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.one_apply]⟩
    have winv : w⁻¹ = w := rfl
    have ww : w * w = 1 := by
      conv_lhs => arg 2; rw [← winv]
      exact mul_inv_cancel w
    have entry : ∀ (A : Matrix (Fin n) (Fin n) ℝ) i j,
        (w.val * A * (w⁻¹).val) i j = A i.rev j.rev := by
      intro A i j
      rw [winv]
      change (w.val * A * w.val) i j = _
      rw [show w.val = (Fin.revPerm : Perm (Fin n)).toPEquiv.toMatrix from rfl,
        PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      simp [Fin.revPerm_symm]
    have to_up : ∀ g ∈ Bminus n, w * g * w⁻¹ ∈ Bplus n := by
      intro g hg i j c
      change (w.val * g.val * (w⁻¹).val) i j = 0
      rw [entry]
      exact hg _ _ (Fin.rev_lt_rev.2 c)
    have to_low : ∀ g ∈ Bplus n, w * g * w⁻¹ ∈ Bminus n := by
      intro g hg i j c
      change (w.val * g.val * (w⁻¹).val) i j = 0
      rw [entry]
      exact hg _ _ (Fin.rev_lt_rev.2 c)
    have back : ∀ g : GL (Fin n) ℝ, w * (w * g * w⁻¹) * w⁻¹ = g := by
      intro g
      rw [winv, show w * (w * g * w) * w = (w * w) * g * (w * w) by group, ww, one_mul, mul_one]
    have map : (Bminus n).map (MulAut.conj w).toMonoidHom = Bplus n := by
      ext x
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact to_up g hg
      · intro hx
        exact ⟨w * x * w⁻¹, to_low x hx, back x⟩
    let φ : Bminus n ≃* Bplus n :=
      (MulEquiv.subgroupMap (MulAut.conj w) (Bminus n)).trans (MulEquiv.subgroupCongr map)
    refine ⟨Bminus n, Bplus n, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_,
      ⟨w, ww, fun i j => ?_, entry, map, φ, fun _ => rfl⟩, ?_, ?_⟩
    · intro h
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have ne : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      let E : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (transvection i1 i0 (1:ℝ))
        (by rw [det_transvection_of_ne _ _ ne]; exact one_ne_zero)
      have hE : E.val = transvection i1 i0 (1:ℝ) := rfl
      have mem : E ∈ Bminus n := by
        intro i j c
        rw [hE, transvection, Matrix.add_apply, one_apply_ne c.ne, zero_add]
        refine single_apply_of_ne _ _ _ _ _ ?_
        rintro ⟨rfl, rfl⟩
        exact absurd c (by simp [i0, i1, Fin.lt_def])
      rw [h] at mem
      have := mem i1 i0 (by simp [i0, i1, Fin.lt_def])
      rw [hE, transvection, Matrix.add_apply, one_apply_ne ne, single_apply_same, zero_add] at this
      exact one_ne_zero this
    · intro g
      constructor
      · rintro ⟨a, b⟩ i j ne
        rcases lt_or_gt_of_ne ne with c | c
        · exact a i j c
        · exact b i j c
      · intro d
        exact ⟨fun i j c => d c.ne, fun i j c => d c.ne'⟩
    · change (Fin.revPerm.permMatrix ℝ) i j = _
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Fin.revPerm_apply, Option.mem_def, Option.some.injEq, Fin.rev_eq_iff]
    · have nz : ∀ (g : Bminus n) i, g.val.val i i ≠ 0 := by
        intro g i c
        have := congrFun (congrFun (show g.val.val * (g.val⁻¹).val = 1 by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) i) i
        rw [(low_mul g.2 (low_inv _ g.2)).2, c, zero_mul, one_apply_eq] at this
        exact zero_ne_one this
      let δ : Bminus n →* (Fin n → ℝˣ) :=
        { toFun := fun g i => Units.mk0 _ (nz g i)
          map_one' := by
            funext i; apply Units.ext
            change (1 : Matrix (Fin n) (Fin n) ℝ) i i = 1
            exact one_apply_eq i
          map_mul' := fun a b => by
            funext i; apply Units.ext
            exact (low_mul a.2 b.2).2 i }
      refine ⟨δ, fun d => ?_, fun _ _ => rfl, fun g => ?_⟩
      · have u : IsUnit (diagonal fun i => (d i : ℝ)) := by
          rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
          exact fun i _ => (d i).ne_zero
        refine ⟨⟨u.unit, fun i j c => diagonal_apply_ne _ c.ne⟩, ?_⟩
        funext i; apply Units.ext
        exact diagonal_apply_eq _ i
      · rw [MonoidHom.mem_ker]
        constructor
        · intro h i
          exact congrArg Units.val (congrFun h i)
        · intro h
          funext i; apply Units.ext
          exact h i
    · -- inverse transpose
      let τ : GL (Fin n) ℝ → GL (Fin n) ℝ := fun g =>
        ⟨(g⁻¹).valᵀ, g.valᵀ,
          by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one],
          by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]⟩
      have ττ : ∀ g, τ (τ g) = g := fun g => by
        apply Units.ext
        change (g.valᵀ)ᵀ = g.val
        rw [transpose_transpose]
      have τmul : ∀ a b, τ (a * b) = τ a * τ b := fun a b => by
        apply Units.ext
        change ((a*b)⁻¹).valᵀ = (a⁻¹).valᵀ * (b⁻¹).valᵀ
        rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]
      have lu : ∀ g ∈ Bminus n, τ g ∈ Bplus n := fun g hg i j c => low_inv g hg j i c
      have ul : ∀ g ∈ Bplus n, τ g ∈ Bminus n := fun g hg i j c => up_inv g hg j i c
      let ψ : Bminus n ≃* Bplus n :=
        { toFun := fun g => ⟨τ g.val, lu _ g.2⟩
          invFun := fun g => ⟨τ g.val, ul _ g.2⟩
          left_inv := fun g => Subtype.ext (ττ _)
          right_inv := fun g => Subtype.ext (ττ _)
          map_mul' := fun a b => Subtype.ext (τmul _ _) }
      refine ⟨ψ, fun g => ?_, ?_⟩
      · change (g.val⁻¹).valᵀ = _
        rw [Matrix.coe_units_inv]
      rintro ⟨P, hP⟩
      let i0 : Fin n := ⟨0, by omega⟩
      let d : Fin n → ℝ := Function.update 1 i0 2
      have pd : ∏ i, d i = 2 := by
        rw [Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
      let D : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal d)
        (by rw [det_diagonal, pd]; norm_num)
      have mem : D ∈ Bminus n := fun i j c => diagonal_apply_ne _ c.ne
      have h := congrArg (fun g : GL (Fin n) ℝ => g.val.det) (hP ⟨D, mem⟩)
      have dD : D.val.det = 2 := by
        change (diagonal d).det = 2
        rw [det_diagonal, pd]
      have inv : (D⁻¹).val.det * D.val.det = 1 := by
        rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
      have PP : P.val.det * (P⁻¹).val.det = 1 := by
        rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
      change ((D⁻¹).valᵀ).det = (P.val * D.val * (P⁻¹).val).det at h
      rw [det_transpose, det_mul, det_mul, mul_right_comm, PP, one_mul, dD] at h
      rw [h, dD] at inv
      norm_num at inv

/-- x.grp.linear.gl-and-sl.03.solution -/
theorem borel_of_gl2_f3 :
    ∃ B U T : Subgroup (GL (Fin 2) (ZMod 3)),
      (∀ g, g ∈ B ↔ g.val 1 0 = 0) ∧
      (∀ g, g ∈ U ↔ g.val 1 0 = 0 ∧ g.val 0 0 = 1 ∧ g.val 1 1 = 1) ∧
      (∀ g, g ∈ T ↔ g.val 1 0 = 0 ∧ g.val 0 1 = 0) ∧
      Nat.card B = 12 ∧ Nat.card U = 3 ∧ Nat.card T = 4 ∧
      ∃ g E F : GL (Fin 2) (ZMod 3),
        g.val = !![1,1;0,2] ∧ E.val = !![1,1;0,1] ∧ F.val = !![1,2;0,1] ∧
        g * E * g⁻¹ = F ∧ E ∈ B ∧ g ∈ B ∧
        {x | ∃ b ∈ B, x = b * E * b⁻¹} = {E, F} ∧ E ≠ F ∧
        Nat.card {b : B // b.val * E = E * b.val} = 6 := by
  have ent : ∀ (a b : GL (Fin 2) (ZMod 3)), (a * b).val = a.val * b.val := fun _ _ => rfl
  have mk : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3), M.det ≠ 0 →
      ∃ g : GL (Fin 2) (ZMod 3), g.val = M := fun M h =>
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M h, rfl⟩
  have det0 : ∀ g : GL (Fin 2) (ZMod 3), g.val.det ≠ 0 := fun g => g.det_ne_zero
  have count : ∀ (P : Matrix (Fin 2) (Fin 2) (ZMod 3) → Prop) [DecidablePred P] (k : ℕ),
      Fintype.card {M : Matrix (Fin 2) (Fin 2) (ZMod 3) // P M ∧ M.det ≠ 0} = k →
      Nat.card {g : GL (Fin 2) (ZMod 3) // P g.val} = k := by
    intro P _ k h
    rw [← h, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨g.val.val, g.2, det0 _⟩) ⟨?_, ?_⟩)
    · intro a b h
      exact Subtype.ext (Units.ext (congrArg Subtype.val h :))
    · rintro ⟨M, hP, hd⟩
      obtain ⟨g, rfl⟩ := mk M hd
      exact ⟨⟨g, hP⟩, rfl⟩
  have upmul : ∀ a b : GL (Fin 2) (ZMod 3), a.val 1 0 = 0 → b.val 1 0 = 0 →
      (a*b).val 1 0 = 0 ∧ (a*b).val 0 0 = a.val 0 0 * b.val 0 0 ∧
      (a*b).val 1 1 = a.val 1 1 * b.val 1 1 := by
    intro a b ha hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  -- closure under inverses follows from finiteness
  have sub : ∀ (S : Set (GL (Fin 2) (ZMod 3))), 1 ∈ S → (∀ a b, a ∈ S → b ∈ S → a * b ∈ S) →
      ∃ H : Subgroup (GL (Fin 2) (ZMod 3)), ∀ g, g ∈ H ↔ g ∈ S := by
    intro S h1 hm
    let M : Submonoid (GL (Fin 2) (ZMod 3)) := { carrier := S, one_mem' := h1, mul_mem' := hm _ _ }
    refine ⟨{ M with inv_mem' := fun {x} hx => ?_ }, fun g => Iff.rfl⟩
    have h : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    change x⁻¹ ∈ M
    rw [h]
    exact M.pow_mem hx _
  obtain ⟨B, hB⟩ := sub {g | g.val 1 0 = 0} (by simp) (fun a b ha hb => (upmul a b ha hb).1)
  obtain ⟨U, hU⟩ := sub {g | g.val 1 0 = 0 ∧ g.val 0 0 = 1 ∧ g.val 1 1 = 1}
    (by simp) (fun a b ha hb => by
      obtain ⟨h1, h2, h3⟩ := upmul a b ha.1 hb.1
      exact ⟨h1, by rw [h2, ha.2.1, hb.2.1, one_mul], by rw [h3, ha.2.2, hb.2.2, one_mul]⟩)
  obtain ⟨T, hT⟩ := sub {g | g.val 1 0 = 0 ∧ g.val 0 1 = 0}
    (by simp) (fun a b ha hb => by
      refine ⟨(upmul a b ha.1 hb.1).1, ?_⟩
      simp [ent, Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2])
  have cB : Nat.card B = 12 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hB)]
    exact count (fun M => M 1 0 = 0) 12 (by decide +kernel)
  have cU : Nat.card U = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hU)]
    exact count (fun M => M 1 0 = 0 ∧ M 0 0 = 1 ∧ M 1 1 = 1) 3 (by decide +kernel)
  have cT : Nat.card T = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hT)]
    exact count (fun M => M 1 0 = 0 ∧ M 0 1 = 0) 4 (by decide +kernel)
  obtain ⟨g, hg⟩ := mk !![1,1;0,2] (by decide)
  obtain ⟨E, hE⟩ := mk !![1,1;0,1] (by decide)
  obtain ⟨F, hF⟩ := mk !![1,2;0,1] (by decide)
  have gE : g * E * g⁻¹ = F := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    rw [ent, ent, hg, hE, hF]; decide
  have mg : g ∈ B := (hB g).2 (show g.val 1 0 = 0 by rw [hg]; rfl)
  have mE : E ∈ B := (hB E).2 (show E.val 1 0 = 0 by rw [hE]; rfl)
  have EF : E ≠ F := fun c => by
    have := congrArg (fun x : GL (Fin 2) (ZMod 3) => x.val 0 1) c
    simp only [hE, hF] at this
    exact absurd this (by decide)
  have dich : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3), M 1 0 = 0 → M.det ≠ 0 →
      M * !![1,1;0,1] = !![1,1;0,1] * M ∨ M * !![1,1;0,1] = !![1,2;0,1] * M := by
    decide +kernel
  have cls : {x | ∃ b ∈ B, x = b * E * b⁻¹} = {E, F} := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases dich b.val ((hB b).1 hb) (det0 b) with h | h
      · left
        rw [mul_inv_eq_iff_eq_mul]
        apply Units.ext
        rwa [ent, ent, hE]
      · right
        rw [Set.mem_singleton_iff, mul_inv_eq_iff_eq_mul]
        apply Units.ext
        rwa [ent, ent, hE, hF]
    · rintro (rfl | rfl)
      · exact ⟨1, one_mem _, by simp⟩
      · exact ⟨g, mg, gE.symm⟩
  have cent : Nat.card {b : B // b.val * E = E * b.val} = 6 := by
    have e : {b : B // b.val * E = E * b.val} ≃
        {x : GL (Fin 2) (ZMod 3) // x.val 1 0 = 0 ∧
          x.val * !![1,1;0,1] = !![1,1;0,1] * x.val} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ B) (fun x => x * E = E * x)).trans
        (Equiv.subtypeEquivRight fun x => by
          rw [hB, Units.ext_iff, ent, ent, hE]; rfl)
    rw [Nat.card_congr e]
    exact count (fun M => M 1 0 = 0 ∧ M * !![1,1;0,1] = !![1,1;0,1] * M) 6 (by decide +kernel)
  exact ⟨B, U, T, hB, hU, hT, cB, cU, cT, g, E, F, hg, hE, hF, gE, mE, mg, cls, EF, cent⟩

/-- x.grp.linear.gl-and-sl.04.solution -/
theorem conjugate_unitriangular {F : Type*} [Field F] (a d b x : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    let g : Matrix (Fin 2) (Fin 2) F := !![a,b;0,d]
    let u : Matrix (Fin 2) (Fin 2) F := !![1,x;0,1]
    let gi : Matrix (Fin 2) (Fin 2) F := !![1/a, -b/(a*d); 0, 1/d]
    g * gi = 1 ∧ gi * g = 1 ∧ g⁻¹ = gi ∧ g * u = !![a, a*x+b; 0, d] ∧
      g * u * g⁻¹ = !![1, a*x/d; 0, 1] := by
  intro g u gi
  have h1 : g * gi = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, gi, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have h2 : gi * g = 1 := mul_eq_one_comm.1 h1
  have h3 : g⁻¹ = gi := inv_eq_right_inv h1
  have h4 : g * u = !![a, a*x+b; 0, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, u, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h3, h4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gi, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

end Arche.Lessons.Sol.L4.B22
