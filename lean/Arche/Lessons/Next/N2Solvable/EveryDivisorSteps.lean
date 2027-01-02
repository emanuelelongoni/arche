import Arche.Lessons.Next.N2Solvable.EveryDivisorSupersolvable
import Arche.Lessons.Catalogue.Actions.NormalisersGrow
import Arche.Lessons.LieRings.MaximalClass
import Arche.Lessons.Solvable.ClimbAChiefSeries

/-!
# Steps 3 to 5 of the proof of `grp.layers.every-divisor`

Names as in the prose: `P` is a normal Sylow `p`-subgroup of `G`, `Q` a complement of `P` in `G`,
`M` a maximal subgroup, `D = P ⊓ M`, `K` a subgroup of index `p` and `E = P ⊓ K`. `Φ P` is the
Frattini subgroup of `P`, as a subgroup of `G`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Solvable.EveryDivisorSteps

open Subgroup Arche.Lessons.Fusion Supersolvable EveryDivisorSupersolvable

variable {G : Type*} [Group G]

theorem le_normaliser {S L : Subgroup G} (h : ∀ s ∈ S, ∀ x ∈ L, s * x * s⁻¹ ∈ L) :
    S ≤ normalizer (L : Set G) := fun s hs => mem_normalizer_iff.2 fun x => ⟨h s hs x, fun hx => by
  have := h s⁻¹ (inv_mem hs) _ hx
  simpa [mul_assoc] using this⟩

/-- From Hall's theorem: in a finite solvable group a Sylow `p`-subgroup `N` has a complement. -/
theorem complement [Finite G] [Group.IsSolvable G] {p : ℕ} (hp : p.Prime) (N : Subgroup G)
    (hN : IsPGroup p N) (hi : ¬ p ∣ N.index) :
    ∃ Q : Subgroup G, N ⊓ Q = ⊥ ∧ N ⊔ Q = ⊤ ∧ Nat.card Q = N.index := by
  have := Fact.mk hp
  obtain ⟨Q, h1, h2⟩ := (Arche.Lessons.Solvable.ClimbAChiefSeries.climbAChiefSeries (G := G)
    ({p}ᶜ : Set ℕ)).1
  obtain ⟨n, hn⟩ := hN.exists_card_eq
  have c1 : Nat.Coprime (Nat.card N) (Nat.card Q) := by
    rw [hn]
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h1 p hp h rfl)
  have c2 : Nat.Coprime N.index Q.index := Nat.Coprime.symm <| Nat.coprime_of_dvd fun k hk hd hd' => by
    have : k = p := not_not.1 (h2 k hk hd)
    exact hi (this ▸ hd')
  have e : Nat.card N * N.index = Nat.card Q * Q.index := by rw [card_mul_index, card_mul_index]
  have e1 : Nat.card Q = N.index := Nat.dvd_antisymm
    (c1.symm.dvd_of_dvd_mul_left (e ▸ dvd_mul_right _ _))
    (c2.dvd_of_dvd_mul_right (e ▸ dvd_mul_left _ _))
  have hc : IsComplement' N Q := isComplement'_of_coprime (by rw [e1, card_mul_index]) c1
  exact ⟨Q, hc.disjoint.eq_bot, hc.sup_eq_top, e1⟩

/-- Step 3: if `P ≤ M`, then `[G : M]` is a prime, because `G/P` is an image of a complement. -/
theorem step3 [Finite G] {P Q M : Subgroup G} [P.Normal] (hPQ : P ⊔ Q = ⊤)
    (hQ : IsSupersolvable Q) (hM : IsCoatom M) (hPM : P ≤ M) : M.index.Prime := by
  have hs : IsSupersolvable (G ⧸ P) := by
    refine of_surjective ((QuotientGroup.mk' P).comp Q.subtype) (fun x => ?_) hQ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.1 (hPQ ▸ mem_top g)
    refine ⟨⟨b, hb⟩, ?_⟩
    change (b : G ⧸ P) = ((a * b : G) : G ⧸ P)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).2 ha, one_mul]
  obtain ⟨h1, h2⟩ := coatom_map P M hPM hM
  exact h2 ▸ index_prime _ _ rfl hs _ h1

section Step4

variable [Finite G] {p : ℕ} [hp : Fact p.Prime] {P M : Subgroup G} [hPn : P.Normal]
  (hP : IsPGroup p P) (hM : IsCoatom M) (hPM : ¬ P ≤ M)

include hP hM hPM in
/-- Step 4: `D = P ⊓ M` is normal in `G`, as normalisers grow in `P`. -/
theorem normal_D : (P ⊓ M).Normal := by
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  have hne : (P ⊓ M).subgroupOf P ≠ ⊤ := fun e => hPM ((subgroupOf_eq_top.1 e).trans inf_le_right)
  obtain ⟨x, hx, hxD⟩ := exists_mem_notMem_of_lt
    (Arche.Lessons.Catalogue.Actions.NormalisersGrow.step hp.out hn hne).1
  have hxN : (x : G) ∈ normalizer ((P ⊓ M : Subgroup G) : Set G) := by
    refine mem_normalizer_iff.2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · exact mem_subgroupOf.1 ((mem_normalizer_iff.1 hx ⟨y, hy.1⟩).1 (mem_subgroupOf.2 hy))
    · have hyP : y ∈ P := by
        have := hPn.conj_mem _ hy.1 (x : G)⁻¹
        simpa [mul_assoc] using this
      exact mem_subgroupOf.1 ((mem_normalizer_iff.1 hx ⟨y, hyP⟩).2 (mem_subgroupOf.2 hy))
  have hMN : M ≤ normalizer ((P ⊓ M : Subgroup G) : Set G) := le_normaliser fun m hm y hy =>
    ⟨hPn.conj_mem _ hy.1 m, M.mul_mem (M.mul_mem hm hy.2) (M.inv_mem hm)⟩
  have hxM : (x : G) ∉ M := fun h => hxD (mem_subgroupOf.2 ⟨x.2, h⟩)
  exact normalizer_eq_top_iff.1 (hM.2 _ (lt_of_le_of_ne hMN fun e => hxM (e ▸ hxN)))

omit hp in
include hM hPM in
/-- Step 4: no normal subgroup of `G` lies strictly between `D` and `P`. -/
theorem between (L : Subgroup G) (hL : L.Normal) (h1 : P ⊓ M ≤ L) (h2 : L ≤ P) :
    L = P ⊓ M ∨ L = P := by
  by_cases h : L ≤ M
  · exact Or.inl (le_antisymm (le_inf h2 h) h1)
  · right
    have e1 := index_eq_relIndex L M (hM.2 _ (right_lt_sup.2 h))
    have e2 := index_eq_relIndex P M (hM.2 _ (right_lt_sup.2 hPM))
    have e3 : L ⊓ M = P ⊓ M := le_antisymm (inf_le_inf_right M h2) (le_inf h1 inf_le_right)
    have e4 := relIndex_mul_relIndex (P ⊓ M) L P h1 h2
    rw [inf_relIndex_left, ← e3, inf_relIndex_left, ← e1, ← e2] at e4
    have e5 : L.relIndex P = 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := M)))
        (by rw [e4, mul_one])
    exact le_antisymm h2 (relIndex_eq_one.1 e5)

/-- The Frattini subgroup of `P`, as a subgroup of `G`. -/
def Φ (P : Subgroup G) : Subgroup G := (frattini P).map P.subtype

omit [Finite G] in
theorem Φ_le (P : Subgroup G) : Φ P ≤ P := map_subtype_le _

omit [Finite G] in
instance : (Φ P).Normal := by
  unfold Φ
  infer_instance

omit [Finite G] hp hPn in
/-- Step 4: `P/Φ(P)` is commutative. -/
theorem commutator_mem_Φ (hn : Group.IsNilpotent P) {x y : G} (hx : x ∈ P) (hy : y ∈ P) :
    x * y * x⁻¹ * y⁻¹ ∈ Φ P :=
  ⟨_, Arche.Lessons.LieRings.MaximalClass.commutator_le_frattini hn
    (commutator_mem_commutator (mem_top (⟨x, hx⟩ : P)) (mem_top (⟨y, hy⟩ : P))), rfl⟩

include hP in
/-- Step 4: `P/D` is commutative, because its Frattini subgroup is normal in `G/D` and not all of
`P/D`, so it is trivial. -/
theorem comm_mod {D : Subgroup G} [hD : D.Normal] (hlt : D < P)
    (hb : ∀ L : Subgroup G, L.Normal → D ≤ L → L ≤ P → L = D ∨ L = P) :
    ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ D := by
  let π := QuotientGroup.mk' D
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective D
  have hker : π.ker = D := QuotientGroup.ker_mk' D
  have hB : (P.map π).Normal := hPn.map π hπ
  have hF : (Φ (P.map π)).Normal := inferInstance
  have hc : (P.map π).comap π = P := comap_map_eq_self (hker.trans_le hlt.le)
  have key : (Φ (P.map π)).comap π = D := by
    refine (hb _ (hF.comap π) (hker.ge.trans (MonoidHom.ker_le_comap π _))
      ((comap_mono (Φ_le _)).trans hc.le)).resolve_right fun e => ?_
    have e1 : Φ (P.map π) = P.map π := comap_injective hπ (e.trans hc.symm)
    have e2 : frattini (P.map π) = ⊤ := by
      refine (eq_top_iff' _).2 fun x => ?_
      obtain ⟨y, hy, hyx⟩ := e1.ge x.2
      exact (Subtype.ext hyx : y = x) ▸ hy
    have e3 : (⊥ : Subgroup (P.map π)) = ⊤ := frattini_nongenerating (by rw [e2, sup_top_eq])
    have e4 : P.map π = ⊥ := (eq_bot_iff_forall _).2 fun x hx => by
      have : (⟨x, hx⟩ : P.map π) ∈ (⊥ : Subgroup (P.map π)) := e3 ▸ mem_top _
      exact congrArg Subtype.val (mem_bot.1 this)
    exact hlt.not_ge (((map_eq_bot_iff P).1 e4).trans hker.le)
  intro x hx y hy
  rw [← key, mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact commutator_mem_Φ (hP.map π).isNilpotent (mem_map_of_mem π hx) (mem_map_of_mem π hy)

omit [Finite G] hPn in
/-- Step 4: a subgroup between `D` and `P` that `Q` normalises is normal in `PQ = G`, because `P/D`
is commutative. -/
theorem normal_of_Q {D Q L : Subgroup G} (hc : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ * y⁻¹ ∈ D)
    (hPQ : P ⊔ Q = ⊤) (h1 : D ≤ L) (h2 : L ≤ P) (hQ : ∀ q ∈ Q, ∀ x ∈ L, q * x * q⁻¹ ∈ L) :
    L.Normal := by
  refine normalizer_eq_top_iff.1 (top_le_iff.1 (hPQ ▸ sup_le (le_normaliser fun g hg x hx => ?_)
    (le_normaliser hQ)))
  have := mul_mem (h1 (hc g hg x (h2 hx))) hx
  simpa using this

include hP in
/-- Step 5: a subgroup `K` of index `p` gives `PK = G`, and `E = P ⊓ K` has the index `p` in `P` and
is normal in `G`. -/
theorem normal_E {K : Subgroup G} (hi : ¬ p ∣ P.index) (hK : K.index = p) :
    P ⊔ K = ⊤ ∧ (P ⊓ K).relIndex P = p ∧ (P ⊓ K).Normal := by
  have hPK : ¬ P ≤ K := fun h => hi (hK ▸ index_dvd_of_le h)
  -- `[P : P ∩ K]` is a power of `p`, greater than `1` and at most `p`
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 (hn ▸ K.relIndex_dvd_card P)
  have hj0 : j ≠ 0 := fun h => hPK (relIndex_eq_one.1 (by rw [hj, h, pow_zero]))
  have hpj : p ≤ p ^ j := Nat.le_self_pow hj0 p
  have hm := relIndex_mul_index (le_sup_right : K ≤ P ⊔ K)
  have hle : p ^ j ≤ K.relIndex (P ⊔ K) :=
    hj ▸ relIndex_le_of_le_right le_sup_left index_ne_zero_of_finite
  have hc0 : (P ⊔ K).index ≠ 0 := index_ne_zero_of_finite
  have hc : (P ⊔ K).index = 1 := by
    have := hp.out.pos
    rw [hK] at hm
    by_contra h
    have : 2 ≤ (P ⊔ K).index := by omega
    nlinarith
  have hPKt : P ⊔ K = ⊤ := index_eq_one.1 hc
  have hr : (P ⊓ K).relIndex P = p := by rw [inf_relIndex_left, ← index_eq_relIndex P K hPKt, hK]
  -- `E` is normal in `P`, as its index is `p`
  have hnil : Group.IsNilpotent P := hP.isNilpotent
  have hnP : ((P ⊓ K).subgroupOf P).Normal :=
    Group.normalizerCondition_of_isNilpotent.normal_of_coatom _ (hP.isCoatom_iff_index_eq_prime.2 hr)
  -- and it is normalised by `K`
  refine ⟨hPKt, hr, normalizer_eq_top_iff.1 (top_le_iff.1 (hPKt ▸ sup_le
    (le_normaliser fun g hg x hx => ?_) (le_normaliser fun k hk x hx => ?_)))⟩
  · exact mem_subgroupOf.1 (hnP.conj_mem ⟨x, hx.1⟩ (mem_subgroupOf.2 hx) ⟨g, hg⟩)
  · exact ⟨hPn.conj_mem _ hx.1 k, K.mul_mem (K.mul_mem hk hx.2) (K.inv_mem hk)⟩

omit hp in
/-- Step 5: `EQ` has the index `[P : E]` in `G`. -/
theorem index_EQ {E Q : Subgroup G} [E.Normal] (hEP : E ≤ P) (hPQ : P ⊔ Q = ⊤)
    (hPQ' : P ⊓ Q = ⊥) : (E ⊔ Q).index = E.relIndex P := by
  have h1 : P ⊔ (E ⊔ Q) = ⊤ := top_le_iff.1 (hPQ ▸ sup_le_sup_left le_sup_right P)
  have h2 : P ⊓ (E ⊔ Q) = E := by
    refine le_antisymm (fun x hx => ?_) (le_inf hEP le_sup_left)
    obtain ⟨e, he, q, hq, rfl⟩ := mem_sup_of_normal_left.1 hx.2
    have : q ∈ P ⊓ Q := ⟨by simpa using mul_mem (inv_mem (hEP he)) hx.1, hq⟩
    rw [hPQ'] at this
    rwa [mem_bot.1 this, mul_one]
  rw [index_eq_relIndex P _ h1, ← inf_relIndex_left, h2]

include hP in
/-- Step 5: `[P : D] = p`. If `E ≤ D`, then `E = D`. Otherwise `DE = P`, and `E/(D ∩ E)` is a layer
of prime order of the supersolvable group `EQ`. -/
theorem step5 {D E Q : Subgroup G} [hD : D.Normal] [hE : E.Normal] (hDP : D < P)
    (hb : ∀ L : Subgroup G, L.Normal → D ≤ L → L ≤ P → L = D ∨ L = P)
    (hEP : E ≤ P) (hEi : E.relIndex P = p) (hPQ : P ⊔ Q = ⊤) (hPQ' : P ⊓ Q = ⊥)
    (hprop : ∀ U : Subgroup G, U ≠ ⊤ → IsSupersolvable U) : D.relIndex P = p := by
  by_cases hED : E ≤ D
  · have h := relIndex_mul_relIndex E D P hED hDP.le
    rw [hEi] at h
    refine ((Nat.dvd_prime hp.out).1 (Dvd.intro_left _ h)).resolve_left fun h1 => ?_
    exact hDP.not_ge (relIndex_eq_one.1 h1)
  have hDE : D ⊔ E = P := (hb _ inferInstance le_sup_left (sup_le hDP.le hEP)).resolve_left
    fun e => hED (e ▸ le_sup_right)
  have hX : E ⊔ Q ≠ ⊤ := fun e => hp.out.ne_one (by
    rw [← hEi, ← index_EQ hEP hPQ hPQ', e, index_top])
  have e1 : D.relIndex P = (D ⊓ E).relIndex E := by
    have : D.relIndex (D ⊔ E) = D.relIndex E := relIndex_sup_left E D
    rw [inf_relIndex_right, ← this, hDE]
  have hEX : E ≤ E ⊔ Q := le_sup_left
  have key := layer_prime (hprop _ hX) ((D ⊓ E).subgroupOf (E ⊔ Q)) (E.subgroupOf (E ⊔ Q))
    (lt_of_le_of_ne (comap_mono inf_le_right) fun e => hED fun x hx => by
      have : (⟨x, hEX hx⟩ : (E ⊔ Q : Subgroup G)) ∈ E.subgroupOf (E ⊔ Q) := mem_subgroupOf.2 hx
      rw [← e] at this
      exact (mem_subgroupOf.1 this).1) fun L hL hL1 hL2 => ?_
  · -- the prime `[P : D]` divides the order of the `p`-group `P`
    rw [relIndex_subgroupOf hEX, ← e1] at key
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    exact (Nat.prime_dvd_prime_iff_eq key hp.out).1
      (key.dvd_of_dvd_pow (hn ▸ D.relIndex_dvd_card P))
  -- a normal subgroup `L` of `EQ` between `D ∩ E` and `E`: look at `DL`
  let L' := L.map (E ⊔ Q).subtype
  have hL'E : L' ≤ E := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_subgroupOf.1 (hL2 hx)
  have hmem (x : (E ⊔ Q : Subgroup G)) : (x : G) ∈ L' ↔ x ∈ L :=
    ⟨fun ⟨y, hy, e⟩ => (Subtype.ext e : y = x) ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  have hDL' : D ⊓ E ≤ L' := fun x hx => ⟨⟨x, hEX hx.2⟩, hL1 (mem_subgroupOf.2 hx), rfl⟩
  -- `DL ∩ E = (D ∩ E)L = L`
  have hded : (D ⊔ L') ⊓ E = L' := by
    refine le_antisymm (fun x hx => ?_) (le_inf le_sup_right hL'E)
    obtain ⟨d, hd, l, hl, rfl⟩ := mem_sup_of_normal_left.1 hx.1
    have hdE := E.mul_mem hx.2 (E.inv_mem (hL'E hl))
    rw [mul_inv_cancel_right] at hdE
    exact mul_mem (hDL' ⟨hd, hdE⟩) hl
  have hDLP : D ⊔ L' ≤ P := sup_le hDP.le (hL'E.trans hEP)
  have hDLn : (D ⊔ L').Normal := by
    refine normal_of_Q (comm_mod hP hDP hb) hPQ le_sup_left hDLP fun q hq x hx => ?_
    obtain ⟨d, hd, l, ⟨y, hy, rfl⟩, rfl⟩ := mem_sup_of_normal_left.1 hx
    rw [← conj_mul]
    exact mul_mem_sup (hD.conj_mem d hd q)
      ⟨_, hL.conj_mem y hy ⟨q, le_sup_right (a := E) hq⟩, rfl⟩
  rcases hb _ hDLn le_sup_left hDLP with e | e
  · left
    ext x
    rw [← hmem, ← hded, e, mem_subgroupOf]
  · right
    ext x
    rw [← hmem, ← hded, e, inf_eq_right.2 hEP, mem_subgroupOf]

end Step4

end Arche.Lessons.Next.N2Solvable.EveryDivisorSteps
