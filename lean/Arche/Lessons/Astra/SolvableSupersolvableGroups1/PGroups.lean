import Arche.Lessons.GroupSeries.ChiefSeriesExist
import Arche.Lessons.Solvable.SupersolvableChiefFactors
import Arche.Lessons.PGroups.PCentre

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.PGroups

open Subgroup Arche.Lessons.GroupSeries Defs Tools ChiefSeriesExist ChiefByFactors
open Arche.Lessons.Solvable.SupersolvableChiefFactors Arche.Lessons.PGroups.PCentre

variable {G : Type*} [Group G] {p n : ℕ}

def Claim (G : Type*) [Group G] (p n : ℕ) : Prop :=
  IsSupersolvable G ∧ ∃ S : Series G, S.length = n ∧ S.IsNormal ∧ S.Strict ∧
    S.FactorsHave fun Q _ => Nat.card Q = p

private lemma finish (hp : p.Prime) (hg : Nat.card G = p^n) (S : Series G)
    (hn : S.IsNormal) (steps : ∀ i < S.length, (tm S (i+1)).relIndex (tm S i) = p) :
    Claim G p n := by
  have eq (i : Fin S.length) : (S.term i.succ).relIndex (S.term i.castSucc) = p := by
    rw [term_succ,term_castSucc]
    exact steps i i.2
  have len : S.length = n := by
    apply pow_right_injective₀ hp.pos hp.ne_one
    dsimp only
    rw [← hg, ← prod_relIndex S]
    simp [eq]
  have hf : S.FactorsHave fun Q _ => Nat.card Q = p :=
    fun i => ⟨normal_of_normal (hn _), eq i⟩
  refine ⟨⟨S,hn,fun i => cyclicFactor_of_prime ⟨(hf i).1, ?_⟩⟩,S,len,hn,?_,hf⟩
  · change ((S.term i.succ).relIndex (S.term i.castSucc)).Prime
    rw [eq]; exact hp
  · intro i he
    exact hp.ne_one ((eq i).symm.trans (relIndex_eq_one.mpr he.ge))

private lemma orderPower (hp : p.Prime) (h : IsPGroup p G) {z : G} (hz : z ≠ 1) :
    ∃ m : ℕ, orderOf (z ^ p^m) = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := IsPGroup.iff_orderOf.mp h z
  cases m with
  | zero => exact (hz (orderOf_eq_one_iff.mp (by simpa using hm))).elim
  | succ m =>
    refine ⟨m,?_⟩
    rw [orderOf_pow_of_dvd (pow_ne_zero m hp.ne_zero)
      (hm ▸ pow_dvd_pow p m.le_succ), hm, pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos m)]

private theorem build (hp : p.Prime) (hg : Nat.card G = p^n) :
    ∃ S : Series G, S.IsNormal ∧ ∀ i < S.length, (tm S (i+1)).relIndex (tm S i) = p := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hg)).1
    exact ⟨trivialSeries G,fun _ => by change (⊤ : Subgroup G).Normal; infer_instance,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (hg ▸ pow_ne_zero _ hp.ne_zero)
    have : Nontrivial (center G) := Finite.one_lt_card_iff_nontrivial.mp
      (hp.one_lt.trans_le (centreFixed hg (Nat.succ_pos _)).2.1)
    obtain ⟨z,hz⟩ := exists_ne (1 : center G)
    obtain ⟨m,hm⟩ := orderPower hp (IsPGroup.of_card hg)
      (show (z : G) ≠ 1 from fun e => hz (Subtype.ext e))
    let Z := zpowers ((z : G) ^ p^m)
    have : Z.Normal := normal_of_le_center (zpowers_le.mpr ((center G).pow_mem z.property _))
    have size : Nat.card Z = p := (Nat.card_zpowers _).trans hm
    have hq : Nat.card (G ⧸ Z) = p^n := by
      have e := Z.card_eq_card_quotient_mul_card_subgroup
      rw [hg, size, pow_succ] at e
      exact Nat.mul_right_cancel hp.pos e.symm
    obtain ⟨Q,hn,hf⟩ := ih hq
    refine ⟨under Z Q, isNormal_iff.mpr fun i => ?_, fun i hi => ?_⟩
    · rcases le_or_gt i Q.length with h|h
      · rw [tm_under h]; exact (isNormal_iff.mp hn i).comap _
      · rw [tm_of_le _ (show (under Z Q).length ≤ i from h)]; infer_instance
    · rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
      · rw [tm_under h,tm_under h.le,relIndex_comap,
          map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z),hf _ h]
      · rw [tm_under_last,tm_under le_rfl,comap_tm_length,relIndex_bot_left,size]

theorem throughCentre (hp : p.Prime) (hg : Nat.card G = p^n) : Claim G p n := by
  obtain ⟨S,hn,hf⟩ := build hp hg
  exact finish hp hg S hn hf

private lemma minimal [Finite G] (hp : p.Prime) (h : IsPGroup p G)
    {N : Subgroup G} (hm : MinimalNormal N) : N ≤ center G ∧ Nat.card N = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn,ne,hmin⟩ := hm
  obtain ⟨_,hc⟩ := IsPGroup.iff_card.mp h
  obtain ⟨c,⟨cn,cz⟩,cne⟩ := Set.not_subset.mp (show ¬ ((N ⊓ center G : Subgroup G) : Set G) ⊆
    (⊥ : Subgroup G) from fun le => (normalFixed hc N ne).2.2 (bot_unique le))
  change c ≠ 1 at cne
  obtain ⟨m,hw⟩ := orderPower hp h cne
  let W := zpowers (c ^ p^m)
  have cw : W ≤ center G := zpowers_le.mpr ((center G).pow_mem cz _)
  have size : Nat.card W = p := (Nat.card_zpowers _).trans hw
  have proper : W ≠ ⊥ := W.one_lt_card_iff_ne_bot.mp (by rw [size]; exact hp.one_lt)
  have eq := (hmin W (normal_of_le_center cw) (zpowers_le.mpr (N.pow_mem cn _))).resolve_left proper
  exact eq ▸ (show W ≤ center G ∧ Nat.card W = p from ⟨cw,size⟩)

theorem chief (hp : p.Prime) (hg : Nat.card G = p^n) :
    Claim G p n ∧ ∀ H K : Subgroup G, IsChiefFactor H K →
      ∀ [K.Normal], inQuotient H K ≤ center (G ⧸ K) ∧ K.relIndex H = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hg ▸ pow_ne_zero _ hp.ne_zero)
  have every (H K : Subgroup G) (hc : IsChiefFactor H K) [K.Normal] :
      inQuotient H K ≤ center (G ⧸ K) ∧ K.relIndex H = p := by
    rw [relIndex_eq_card_map]
    exact minimal hp ((IsPGroup.of_card hg).to_quotient K)
      ((chiefFactor_iff hc.1 hc.2.2.1).mp hc)
  have steps (S : Series G) (hs : S.IsChief) (i : ℕ) (hi : i < S.length) :
      (tm S (i+1)).relIndex (tm S i) = p := by
    have := isNormal_iff.mp hs.1 (i+1)
    exact (every _ _ ((isChief_iff.mp hs).2 i hi)).2
  obtain ⟨S,hs,_⟩ := chief_of_all (G := G) (fun S hs => factorsHave_iff.mpr fun i hi => by
    have := isNormal_iff.mp hs.1 (i+1)
    apply primeFactor_iff.mpr
    rw [steps S hs i hi]
    exact hp)
  exact ⟨finish hp hg S hs.1 (steps S hs), every⟩

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.PGroups
