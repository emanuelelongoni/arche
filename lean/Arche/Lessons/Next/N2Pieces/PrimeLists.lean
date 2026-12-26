import Arche.Lessons.Next.N2Pieces.Factors
import Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ
import Arche.Lessons.Catalogue.Sylow.NonabelianOrderPQIsAffine
import Arche.Lessons.Cosets.QuotientByCentre

/-! # Which lists of primes belong to only one group

Certificate for `grp.pieces.prime-lists.proof`. -/

namespace Arche.Lessons.Next.N2Pieces.PrimeLists

open TauCeti Subgroup Factors
open Arche.Lessons.Catalogue.Sylow

universe u

/-- The order is the product of the list. -/
theorem card_of_factors (M : Multiset Nat.Primes) : ∀ {G : Type u} [Group G] [Finite G],
    compositionFactors G = M.map cyc → Nat.card G = product M := by
  induction h : Multiset.card M generalizing M with
  | zero =>
    intro G _ _ hG
    obtain rfl := Multiset.card_eq_zero.1 h
    have : Subsingleton G := compositionFactors_eq_zero_iff.1 hG
    simp
  | succ k ih =>
    intro G _ _ hG
    have : Nontrivial G := by
      by_contra triv
      rw [compositionFactors_eq_zero_iff.2 (not_nontrivial_iff_subsingleton.1 triv), eq_comm,
        Multiset.map_eq_zero] at hG
      simp [hG] at h
    obtain ⟨N, _, _, hN⟩ := second_term G
    rw [hG] at hN
    obtain ⟨p, hp, hpc⟩ := Multiset.mem_map.1 (hN ▸ Multiset.mem_cons_self _ _)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hp
    rw [Multiset.map_cons, ← hpc, Multiset.cons_inj_right] at hN
    obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.1 hpc
    rw [card_eq_card_quotient_mul_card_subgroup N, ← Nat.card_congr e.toEquiv, card_C,
      ih M (by simpa using h) hN.symm, product_cons]

/-- The two conditions on a list `M` of primes: the primes are different, and none divides another
one minus one. -/
def Good (M : Multiset Nat.Primes) : Prop :=
  M.Nodup ∧ ∀ p ∈ M, ∀ q ∈ M, ¬ (p : ℕ) ∣ q - 1

/-- The cyclic group with the product of the list as its number of elements. -/
abbrev Cyc (M : Multiset Nat.Primes) : Type := Multiplicative (ZMod (product M))

instance (M : Multiset Nat.Primes) : NeZero (product M) := ⟨(product_pos M).ne'⟩

instance (M : Multiset Nat.Primes) : Finite (Cyc M) := inferInstanceAs (Finite (ZMod _))

theorem card_Cyc (M : Multiset Nat.Primes) : Nat.card (Cyc M) = product M := Nat.card_zmod _

theorem pow_card {G : Type*} [Group G] {n : ℕ} (h : Nat.card G = n) (g : G) : g ^ n = 1 :=
  h ▸ pow_card_eq_one'

/-- A cyclic group has the pieces of the list of primes in its order, since it contains cyclic
subgroups with `n / p₁`, `n / (p₁ p₂)`, … elements. -/
theorem cyclic_factors (M : Multiset Nat.Primes) : ∀ {G : Type u} [Group G] [Finite G],
    IsCyclic G → Nat.card G = product M → compositionFactors G = M.map cyc := by
  induction M using Multiset.induction_on with
  | empty =>
    intro G _ _ _ h
    exact compositionFactors_eq_zero_iff.2
      (Finite.card_le_one_iff_subsingleton.1 (h.trans product_zero).le)
  | cons p M ih =>
    intro G _ _ cyclic h
    rw [product_cons] at h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    have : IsMulCommutative G := inferInstance
    have card : Nat.card (zpowers (g ^ (p : ℕ))) = product M := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd p.2.ne_zero (hg ▸ h ▸ dvd_mul_right _ _), hg, h,
        Nat.mul_div_cancel_left _ p.2.pos]
    have nor : (zpowers (g ^ (p : ℕ))).Normal :=
      ⟨fun n hn x => by rwa [mul_comm' x n, mul_inv_cancel_right]⟩
    have quot : Nat.card (G ⧸ zpowers (g ^ (p : ℕ))) = p := by
      have := card_eq_card_quotient_mul_card_subgroup (zpowers (g ^ (p : ℕ)))
      rw [h, card] at this
      exact (Nat.eq_of_mul_eq_mul_right (product_pos M) this).symm
    rw [factors_of_quotient_prime _ quot, ih (inferInstance : IsCyclic _) card, Multiset.map_cons]

theorem Cyc_factors (M : Multiset Nat.Primes) : compositionFactors (Cyc M) = M.map cyc :=
  cyclic_factors M inferInstance (card_Cyc M)

/-- Step 1. If `p` occurs twice, `C_p × C_{n/p}` has the same pieces, and it is not `C_n`, since
`g ^ (n / p) = e` for all its elements. -/
theorem step1 (p : Nat.Primes) (M : Multiset Nat.Primes) (hp : p ∈ M) :
    compositionFactors (C p × Cyc M) = (p ::ₘ M).map cyc ∧
      ¬ Nonempty (C p × Cyc M ≃* Cyc (p ::ₘ M)) := by
  constructor
  · rw [compositionFactors_prod, factors_of_prime (card_C p), Cyc_factors, Multiset.map_cons]
    rfl
  · rintro ⟨e⟩
    have dvd : (p : ℕ) ∣ product M := by
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hp
      exact product_cons p M' ▸ dvd_mul_right _ _
    have power (g : C p × Cyc M) : g ^ product M = 1 := by
      refine Prod.ext ?_ ?_
      · obtain ⟨c, hc⟩ := dvd
        change g.1 ^ product M = 1
        rw [hc, pow_mul, pow_card (card_C p), one_pow]
      · exact pow_card (card_Cyc M) g.2
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Cyc (p ::ₘ M))
    have hg := hg.trans ((card_Cyc (p ::ₘ M)).trans (product_cons p M))
    have one : g ^ product M = 1 := by
      have := congrArg e (power (e.symm g))
      rwa [map_pow, map_one, e.apply_symm_apply] at this
    have le := Nat.le_of_dvd (product_pos M) (orderOf_dvd_iff_pow_eq_one.2 one)
    rw [hg] at le
    have := Nat.mul_le_mul_right (product M) p.2.two_le
    have := product_pos M
    omega

/-- The translations inside the group of the maps `x ↦ a x + b` with `a ^ p = 1`. -/
def translations (p q : ℕ) : Subgroup (AffineMapsOfOrderPQ.Aff p q) where
  carrier := {σ | ∃ d : ZMod q, (σ : Equiv.Perm (ZMod q)) = AffineMapsOfOrderPQ.f 1 d}
  one_mem' := ⟨0, (AffineMapsOfOrderPQ.f_one q).symm⟩
  mul_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨d, rfl⟩ ⟨d', rfl⟩
    exact ⟨d' + d, by simp [AffineMapsOfOrderPQ.f_mul]⟩
  inv_mem' := by
    rintro ⟨_, _⟩ ⟨d, rfl⟩
    exact ⟨-d, by simp [AffineMapsOfOrderPQ.f_inv]⟩

theorem translations_normal (p q : ℕ) : (translations p q).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, _⟩ ⟨d, rfl⟩ ⟨_, c, hc, b, rfl⟩
  refine ⟨c * d, ?_⟩
  change AffineMapsOfOrderPQ.f c b * AffineMapsOfOrderPQ.f 1 d * (AffineMapsOfOrderPQ.f c b)⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul, AffineMapsOfOrderPQ.f_mul, AffineMapsOfOrderPQ.f_mul]
  simp [add_comm]

theorem card_translations (p q : ℕ) : Nat.card (translations p q) = q := by
  let e : ZMod q → translations p q := fun d =>
    ⟨⟨AffineMapsOfOrderPQ.f 1 d, 1, one_pow p, d, rfl⟩, d, rfl⟩
  have bij : Function.Bijective e := by
    constructor
    · intro d d' h
      exact (AffineMapsOfOrderPQ.f_injective (congrArg (fun x => (x.1.1 : Equiv.Perm _)) h)).2
    · rintro ⟨⟨σ, hσ⟩, d, h⟩
      exact ⟨d, Subtype.ext (Subtype.ext h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective e bij), Nat.card_zmod]

/-- Step 2. If `p` divides `q - 1`, the product of the affine group with `p q` elements and a cyclic
group has the pieces of the list, and it is not commutative. -/
theorem step2 (p q : Nat.Primes) (M : Multiset Nat.Primes) (h : (p : ℕ) ∣ q - 1) :
    ∃ _ : Finite (AffineMapsOfOrderPQ.Aff p q × Cyc M),
      compositionFactors (AffineMapsOfOrderPQ.Aff p q × Cyc M) = (p ::ₘ q ::ₘ M).map cyc ∧
      ¬ Nonempty (AffineMapsOfOrderPQ.Aff p q × Cyc M ≃* Cyc (p ::ₘ q ::ₘ M)) := by
  have lt : (p : ℕ) < q := by
    have := Nat.le_of_dvd (by have := q.2.two_le; omega) h
    have := q.2.two_le
    omega
  obtain ⟨⟨-, card, -⟩, -, noncomm⟩ := AffineMapsOfOrderPQ.certificate p.2 q.2 lt h
  have fin : Finite (AffineMapsOfOrderPQ.Aff p q) :=
    Nat.finite_of_card_ne_zero (card ▸ (Nat.mul_pos p.2.pos q.2.pos).ne')
  refine ⟨inferInstance, ?_, ?_⟩
  · have nor := translations_normal p q
    have quot : Nat.card (AffineMapsOfOrderPQ.Aff p q ⧸ translations p q) = p := by
      have := card_eq_card_quotient_mul_card_subgroup (translations p q)
      rw [card, card_translations] at this
      exact (Nat.eq_of_mul_eq_mul_right q.2.pos this).symm
    rw [compositionFactors_prod, factors_of_quotient_prime _ quot,
      factors_of_prime (card_translations p q), Cyc_factors, Multiset.map_cons, Multiset.map_cons,
      Multiset.cons_add, Multiset.singleton_add]
  · rintro ⟨e⟩
    refine noncomm fun σ hσ τ hτ => ?_
    have := e.injective (a₁ := (⟨σ, hσ⟩, 1) * (⟨τ, hτ⟩, 1)) (a₂ := (⟨τ, hτ⟩, 1) * (⟨σ, hσ⟩, 1))
      (by rw [map_mul, map_mul, mul_comm])
    exact congrArg (fun x => (x.1.1 : Equiv.Perm (ZMod q))) this

/-- The number of units modulo a product of different primes. -/
theorem totient_product (M : Multiset Nat.Primes) (hM : M.Nodup) :
    (product M).totient = (M.map fun q : Nat.Primes => (q : ℕ) - 1).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [Multiset.nodup_cons] at hM
    rw [product_cons, Multiset.map_cons, Multiset.prod_cons, Nat.totient_mul (coprime hM.1),
      Nat.totient_prime p.2, ih hM.2]
where
  coprime {p : Nat.Primes} {M : Multiset Nat.Primes} (h : p ∉ M) :
      (p : ℕ).Coprime (product M) := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons q M ih =>
      rw [Multiset.mem_cons, not_or] at h
      rw [product_cons]
      exact Nat.Coprime.mul_right
        ((Nat.coprime_primes p.2 q.2).2 fun e => h.1 (Subtype.ext e)) (ih h.2)

/-- In an abelian group with elements of different prime orders, their product has the product of
the primes as its order. -/
theorem element {G : Type u} [Group G] [Finite G] (comm : ∀ a b : G, a * b = b * a)
    (M : Multiset Nat.Primes) (hM : M.Nodup) (dvd : ∀ p ∈ M, (p : ℕ) ∣ Nat.card G) :
    ∃ g : G, orderOf g = product M := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons p M ih =>
    rw [Multiset.nodup_cons] at hM
    obtain ⟨g, hg⟩ := ih hM.2 fun q hq => dvd q (Multiset.mem_cons_of_mem hq)
    have := Fact.mk p.2
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) (p : ℕ)
      (dvd p (Multiset.mem_cons_self p M))
    refine ⟨x * g, ?_⟩
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (comm x g)
      (by rw [hx, hg]; exact totient_product.coprime hM.1), hx, hg, product_cons]

/-- Step 3. Under the two conditions a group with these pieces is cyclic. -/
theorem step3 : ∀ (k : ℕ) (M : Multiset Nat.Primes), Multiset.card M = k → Good M →
    ∀ {G : Type u} [Group G] [Finite G], compositionFactors G = M.map cyc →
      IsCyclic G ∧ Nat.card G = product M := by
  intro k
  induction k with
  | zero =>
    intro M hk _ G _ _ h
    obtain rfl := Multiset.card_eq_zero.1 hk
    have : Subsingleton G := compositionFactors_eq_zero_iff.1 h
    exact ⟨inferInstance, by simp⟩
  | succ k ih =>
    intro L hk good G _ _ h
    have : Nontrivial G := by
      by_contra triv
      rw [not_nontrivial_iff_subsingleton] at triv
      rw [compositionFactors_eq_zero_iff.2 triv, eq_comm, Multiset.map_eq_zero] at h
      simp [h] at hk
    -- the second term `N` of a composition series, with `G / N` of order `p`
    obtain ⟨N, nor, _, hN⟩ := second_term G
    rw [h] at hN
    obtain ⟨p, hp, hpc⟩ := Multiset.mem_map.1 (hN ▸ Multiset.mem_cons_self _ _)
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hp
    rw [Multiset.map_cons, ← hpc, Multiset.cons_inj_right] at hN
    have quot : Nat.card (G ⧸ N) = p := by
      obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.1 hpc
      rw [← Nat.card_congr e.toEquiv, card_C]
    have goodM : Good M := ⟨(Multiset.nodup_cons.1 good.1).2, fun a ha b hb =>
      good.2 a (Multiset.mem_cons_of_mem ha) b (Multiset.mem_cons_of_mem hb)⟩
    obtain ⟨cyclic, cardN⟩ := ih M (by simpa using hk) goodM hN.symm
    have cardG : Nat.card G = p * product M := by
      rw [card_eq_card_quotient_mul_card_subgroup N, quot, cardN]
    have : IsMulCommutative N := inferInstance
    -- `G` acts on `N` by conjugation, and `N` acts trivially
    let φ : G →* MulAut N := MulAut.conjNormal
    have triv : N ≤ φ.ker := fun n hn => by
      rw [MonoidHom.mem_ker]
      ext x
      have := congrArg Subtype.val (mul_comm' (⟨n, hn⟩ : N) x)
      simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply]
      rw [show n * (x : G) = x * n from this, mul_inv_cancel_right]
    -- the image has `1` or `p` elements, and not `p`
    have image : Nat.card φ.range ∣ p := by
      rw [← Subgroup.index_ker, ← quot, ← Subgroup.index_eq_card]
      exact index_dvd_of_le triv
    have aut : Nat.card (MulAut N) = (M.map fun q : Nat.Primes => (q : ℕ) - 1).prod := by
      rw [IsCyclic.card_mulAut, cardN, totient_product M goodM.1]
    have one : Nat.card φ.range = 1 := by
      refine ((Nat.dvd_prime p.2).1 image).resolve_right fun e => ?_
      have div : (p : ℕ) ∣ (M.map fun q : Nat.Primes => (q : ℕ) - 1).prod :=
        aut ▸ e ▸ card_subgroup_dvd_card φ.range
      obtain ⟨_, ha, hd⟩ := p.2.prime.exists_mem_multiset_dvd div
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ha
      exact good.2 p (Multiset.mem_cons_self p M) q (Multiset.mem_cons_of_mem hq) hd
    have central : N ≤ center G := fun n hn => by
      rw [mem_center_iff]
      intro g
      have : φ g = 1 := by
        have bot := Subgroup.card_eq_one.1 one
        exact Subgroup.mem_bot.1 (bot ▸ ⟨g, rfl⟩ : φ g ∈ (⊥ : Subgroup (MulAut N)))
      have := congrArg (fun a : MulAut N => (a ⟨n, hn⟩ : G)) this
      simp only [φ, MulAut.conjNormal_apply, MulAut.one_apply] at this
      exact mul_inv_eq_iff_eq_mul.1 this
    -- the quotient by the centre is cyclic, so `G` is commutative
    have := Fact.mk p.2
    have cyclicQ : IsCyclic (G ⧸ N) := isCyclic_of_prime_card quot
    have cyclicZ : IsCyclic (G ⧸ center G) :=
      isCyclic_of_surjective (QuotientGroup.map N (center G) (MonoidHom.id G) central)
        (fun x => QuotientGroup.induction_on x fun g => ⟨QuotientGroup.mk g, rfl⟩)
    have comm : ∀ x y : G, x * y = y * x :=
      (Cosets.QuotientByCentre.cyclicQuotientByCentreByPowerProducts cyclicZ).1
    -- elements of the different prime orders
    have card : Nat.card G = product (p ::ₘ M) := by rw [cardG, product_cons]
    obtain ⟨g, hg⟩ := element comm (p ::ₘ M) good.1 fun q hq => by
      obtain ⟨M', e⟩ := Multiset.exists_cons_of_mem hq
      rw [card, e, product_cons]
      exact dvd_mul_right _ _
    exact ⟨isCyclic_of_orderOf_eq_card g (hg.trans card.symm), card⟩

/-- Up to isomorphism there is exactly one group whose pieces are the cyclic groups with
`p 0, …, p (k - 1)` elements. -/
def OnlyOne {k : ℕ} (p : Fin k → Nat.Primes) : Prop :=
  ∃ (G : Type) (_ : Group G), HasPieces G (fun i => C (p i)) ∧
    ∀ (H : Type) (_ : Group H), HasPieces H (fun i => C (p i)) → Nonempty (H ≃* G)

/-- The list as a multiset. -/
def list {k : ℕ} (p : Fin k → Nat.Primes) : Multiset Nat.Primes := Finset.univ.val.map p

theorem pieces_iff {k : ℕ} (p : Fin k → Nat.Primes) (G : Type u) [Group G] :
    HasPieces G (fun i => C (p i)) ↔
      ∃ _ : Finite G, compositionFactors G = (list p).map cyc := by
  rw [hasPieces_iff]
  simp only [list, Multiset.map_map]
  rfl

theorem good_iff {k : ℕ} (p : Fin k → Nat.Primes) :
    Good (list p) ↔ Function.Injective p ∧ ∀ i j, ¬ (p i : ℕ) ∣ p j - 1 := by
  refine and_congr ?_ (by simp [list])
  rw [list, Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
  simp [Function.Injective]

theorem onlyOne_iff {k : ℕ} (p : Fin k → Nat.Primes) : OnlyOne p ↔ Good (list p) := by
  classical
  have cyclic : HasPieces (Cyc (list p)) (fun i => C (p i)) :=
    (pieces_iff p _).2 ⟨inferInstance, Cyc_factors _⟩
  constructor
  · rintro ⟨G, _, -, only⟩
    -- every group with these pieces is `C_n`
    have same (H : Type) [Group H] (h : HasPieces H (fun i => C (p i))) :
        Nonempty (H ≃* Cyc (list p)) :=
      ⟨(only H _ h).some.trans (only _ _ cyclic).some.symm⟩
    constructor
    · by_contra dup
      obtain ⟨a, ha⟩ := by simpa only [Multiset.nodup_iff_ne_cons_cons, not_forall, not_not]
        using dup
      obtain ⟨M, hM⟩ := ha
      obtain ⟨same_pieces, no⟩ := step1 a (a ::ₘ M) (Multiset.mem_cons_self a M)
      rw [← hM] at same_pieces no
      exact no (same _ ((pieces_iff p _).2 ⟨inferInstance, same_pieces⟩))
    · intro a ha b hb dvd
      have ne : a ≠ b := by
        rintro rfl
        have := Nat.le_of_dvd (by have := a.2.two_le; omega) dvd
        have := a.2.two_le
        omega
      obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem
        ((Multiset.mem_cons.1 (hM' ▸ hb)).resolve_left ne.symm)
      obtain ⟨fin, same_pieces, no⟩ := step2 a b M dvd
      rw [← hM'] at same_pieces no
      exact no (same _ ((pieces_iff p _).2 ⟨fin, same_pieces⟩))
  · intro good
    refine ⟨Cyc (list p), inferInstance, cyclic, fun H _ h => ?_⟩
    obtain ⟨fin, h⟩ := (pieces_iff p H).1 h
    obtain ⟨c, card⟩ := step3 _ _ rfl good h
    exact ⟨mulEquivOfCyclicCardEq (card.trans (card_Cyc _).symm)⟩

/-- The prime `3`. -/
def three : Nat.Primes := ⟨3, by norm_num⟩
/-- The prime `7`. -/
def seven : Nat.Primes := ⟨7, by norm_num⟩
/-- The primes `3` and `7`. -/
abbrev threeSeven : Fin 2 → Nat.Primes := ![three, seven]

theorem list_threeSeven :
    list threeSeven = three ::ₘ seven ::ₘ 0 := by
  simp [list, Fin.univ_succ]

theorem product_threeSeven : product (list threeSeven) = 3 * 7 := by
  rw [list_threeSeven, product_cons, product_cons, product_zero]; rfl

/-- A commutative group with `21` elements is cyclic. -/
theorem commutative_21 {G : Type u} [Group G] (h : Nat.card G = 3 * 7)
    (comm : ∀ x y : G, x * y = y * x) : Nonempty (G ≃* Cyc (list threeSeven)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have card : Nat.card G = product (list threeSeven) := by
    rw [h, product_threeSeven]
  obtain ⟨g, hg⟩ := element comm (list threeSeven) (by rw [list_threeSeven]; decide)
    (fun p hp => by
      obtain ⟨M, e⟩ := Multiset.exists_cons_of_mem hp
      rw [card, e, product_cons]
      exact dvd_mul_right _ _)
  have := isCyclic_of_orderOf_eq_card g (hg.trans card.symm)
  exact ⟨mulEquivOfCyclicCardEq (card.trans (card_Cyc _).symm)⟩

/-- A group with `21` elements that is not commutative is the affine one
(`grp.sylow.nonabelian-order-pq-is-affine`, from the catalogue). -/
theorem noncommutative_21 {G : Type u} [Group G] (h : Nat.card G = 3 * 7)
    (nab : ¬ ∀ x y : G, x * y = y * x) :
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    Nonempty (G ≃* NonabelianOrderPQIsAffine.Aff 3 7) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by omega)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by omega)
  obtain ⟨⟨s, ⟨-, -, hs⟩, -⟩, all⟩ :=
    NonabelianOrderPQIsAffine.affine (by norm_num) h nab x y hx hy
  obtain ⟨-, -, -, -, -, φ, -⟩ := all s hs
  exact ⟨φ⟩

/-- The list `3, 7` belongs to exactly two groups. -/
theorem three_seven : ∃ (A B : Type) (_ : Group A) (_ : Group B),
    HasPieces A (fun i => C (threeSeven i)) ∧ HasPieces B (fun i => C (threeSeven i)) ∧
    ¬ Nonempty (B ≃* A) ∧
    ∀ (H : Type u) [Group H], HasPieces H (fun i => C (threeSeven i)) →
      Nonempty (H ≃* A) ∨ Nonempty (H ≃* B) := by
  obtain ⟨fin, same_pieces, no⟩ := step2 three seven 0 (by decide)
  rw [← list_threeSeven] at same_pieces no
  refine ⟨Cyc (list threeSeven), _, inferInstance, inferInstance,
    (pieces_iff _ _).2 ⟨inferInstance, Cyc_factors _⟩, (pieces_iff _ _).2 ⟨fin, same_pieces⟩, no,
    fun H _ h => ?_⟩
  obtain ⟨_, h⟩ := (pieces_iff _ H).1 h
  by_cases comm : ∀ x y : H, x * y = y * x
  · exact .inl (commutative_21 ((card_of_factors _ h).trans product_threeSeven) comm)
  · obtain ⟨e⟩ := noncommutative_21 ((card_of_factors _ h).trans product_threeSeven) comm
    obtain ⟨e'⟩ := noncommutative_21 ((card_of_factors _ same_pieces).trans product_threeSeven)
      fun c => no (commutative_21 ((card_of_factors _ same_pieces).trans product_threeSeven) c)
    exact .inr ⟨e.trans e'.symm⟩

/-- **`grp.pieces.prime-lists.proof`.** For primes `p 0, …, p (k - 1)`, `k ≥ 0`, there is exactly one
group with the pieces `C_{p i}` if and only if the primes are different and none divides another one
minus one. Every group with these pieces, in any universe, is then cyclic with the product as its
order. The lists `3, 5, 17` and `5, 7, 13` belong to one group, and `3, 7` to exactly two. -/
theorem prime_lists :
    (∀ {k : ℕ} (p : Fin k → Nat.Primes),
      (OnlyOne p ↔ Function.Injective p ∧ ∀ i j, ¬ (p i : ℕ) ∣ p j - 1) ∧
      ((Function.Injective p ∧ ∀ i j, ¬ (p i : ℕ) ∣ p j - 1) →
        ∀ (G : Type u) [Group G], HasPieces G (fun i => C (p i)) →
          IsCyclic G ∧ Nat.card G = ∏ i, (p i : ℕ))) ∧
    OnlyOne ![⟨3, by norm_num⟩, ⟨5, by norm_num⟩, ⟨17, by norm_num⟩] ∧
    OnlyOne ![⟨5, by norm_num⟩, ⟨7, by norm_num⟩, ⟨13, by norm_num⟩] ∧
    (¬ OnlyOne threeSeven ∧ ∃ (A B : Type) (_ : Group A) (_ : Group B),
      HasPieces A (fun i => C (threeSeven i)) ∧ HasPieces B (fun i => C (threeSeven i)) ∧
      ¬ Nonempty (B ≃* A) ∧ ∀ (H : Type u) [Group H], HasPieces H (fun i => C (threeSeven i)) →
        Nonempty (H ≃* A) ∨ Nonempty (H ≃* B)) := by
  refine ⟨fun p => ⟨(onlyOne_iff p).trans (good_iff p), fun good G _ h => ?_⟩, ?_, ?_, ?_, three_seven⟩
  · obtain ⟨fin, h⟩ := (pieces_iff p G).1 h
    obtain ⟨c, card⟩ := step3 _ _ rfl ((good_iff p).2 good) h
    refine ⟨c, card.trans ?_⟩
    simp only [product, list, Multiset.map_map]
    rfl
  · rw [onlyOne_iff, good_iff]; decide
  · rw [onlyOne_iff, good_iff]; decide
  · rw [onlyOne_iff, good_iff]; decide

end Arche.Lessons.Next.N2Pieces.PrimeLists
