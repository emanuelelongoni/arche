import Arche.Lessons.PGroups.CentralChain
import Arche.Lessons.PGroups.PCentre

namespace Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around
open Subgroup Arche.Lessons.PGroups

variable {G : Type*} [Group G] [Finite G] {p n k : ℕ} [hp : Fact p.Prime]

private lemma liftCard (Z : Subgroup G) [Z.Normal] (B : Subgroup (G ⧸ Z)) :
    Nat.card (B.comap (QuotientGroup.mk' Z)) = Nat.card B * Nat.card Z := by
  have e := (B.comap (QuotientGroup.mk' Z)).card_mul_index
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z),
    Z.card_eq_card_quotient_mul_card_subgroup, ← B.card_mul_index, mul_right_comm _ B.index] at e
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) e

private lemma imageCard {Z N : Subgroup G} [Z.Normal] (h : Z ≤ N) :
    Nat.card (N.map (QuotientGroup.mk' Z)) * Nat.card Z = Nat.card N := by
  rw [← liftCard, comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact h)]

private lemma centralSub (hg : Nat.card G = p^n) (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) :
    ∃ Z : Subgroup G, Z.Normal ∧ Z ≤ N ∧ Nat.card Z = p := by
  let A := N ⊓ center G
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
    (hp.out.one_lt.trans_le (PCentre.normalFixed hg N hn).2.1)
  obtain ⟨a,ha⟩ := (nontrivial_iff_exists_ne (1 : A)).mp this
  obtain ⟨r,hr⟩ := IsPGroup.iff_orderOf.mp ((IsPGroup.of_card hg).to_subgroup A) a
  cases r with
  | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hr))).elim
  | succ r =>
    let z : G := (a ^ p^r : A)
    have h : zpowers z ≤ A := zpowers_le.mpr (a ^ p^r : A).property
    refine ⟨_,normal_of_le_center (h.trans inf_le_right),h.trans inf_le_left,?_⟩
    rw [Nat.card_zpowers]
    unfold z
    rw [orderOf_coe, orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero)
      (by rw [hr]; exact pow_dvd_pow p (Nat.le_succ r)), hr,
      Nat.pow_div (Nat.le_succ r) hp.out.pos, show r+1-r=1 by omega, pow_one]

private lemma below (hg : Nat.card G = p^n) (N : Subgroup G) [hn : N.Normal]
    (hc : Nat.card N = p^k) (j : ℕ) (hj : j ≤ k) :
    ∃ M : Subgroup G, M.Normal ∧ M ≤ N ∧ Nat.card M = p^j := by
  induction n generalizing G k j
  all_goals
    rcases j with _|j
    · exact ⟨⊥,inferInstance,bot_le,by rw [pow_zero,card_bot]⟩
    rcases k with _|k
    · omega
    have ne : N ≠ ⊥ := fun e => (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.out.one_lt).ne
      (hc.symm.trans (card_eq_one.mpr e)).symm
  · have h := N.card_subgroup_dvd_card
    rw [hg,pow_zero] at h
    exact (ne (card_eq_one.mp (Nat.dvd_one.mp h))).elim
  case succ.succ.succ n ih _ _ =>
      obtain ⟨Z,hz,le,hpZ⟩ := centralSub hg N ne
      let f := QuotientGroup.mk' Z
      have q : Nat.card (G ⧸ Z) = p^n := by
        have e := Z.card_eq_card_quotient_mul_card_subgroup
        rw [hg,pow_succ,hpZ] at e
        exact Nat.eq_of_mul_eq_mul_right hp.out.pos e.symm
      have c := imageCard le
      rw [hpZ,hc,pow_succ] at c
      have : (N.map f).Normal := hn.map f (QuotientGroup.mk'_surjective _)
      obtain ⟨B,hb,hsub,hbcard⟩ := ih q (N.map f)
        (Nat.eq_of_mul_eq_mul_right hp.out.pos c) j (by omega)
      refine ⟨B.comap f,hb.comap f,(comap_mono hsub).trans ?_,?_⟩
      · exact (comap_map_eq_self (by unfold f; rw [QuotientGroup.ker_mk']; exact le)).le
      · rw [liftCard,hbcard,hpZ,pow_succ]

private lemma above (hg : Nat.card G = p^n) (N : Subgroup G) [N.Normal]
    (hc : Nat.card N = p^k) (j : ℕ) (hj : k ≤ j) (hjn : j ≤ n) :
    ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ Nat.card M = p^j := by
  have q : Nat.card (G ⧸ N) = p^(n-k) := by
    have e := N.card_mul_index
    rw [hc,hg,← pow_mul_pow_sub p (hj.trans hjn)] at e
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) e
  obtain ⟨C,_,_,_,norm,card,_⟩ := CentralChain.central_chain q
  let i : Fin (n-k+1) := ⟨j-k,by omega⟩
  refine ⟨(C i).comap (QuotientGroup.mk' N),(norm i).comap _,?_,?_⟩
  · exact (QuotientGroup.ker_mk' N).symm.le.trans (ker_le_comap _ _)
  · rw [liftCard,card,hc,← pow_add,Nat.sub_add_cancel hj]

private lemma central (hg : Nat.card G = p^n) {U V : Subgroup G} [U.Normal] [hv : V.Normal]
    (le : U ≤ V) (hu : Nat.card U = p^k) (hc : Nat.card V = p^(k+1)) :
    V.map (QuotientGroup.mk' U) ≤ center (G ⧸ U) := by
  let B := V.map (QuotientGroup.mk' U)
  have : B.Normal := hv.map _ (QuotientGroup.mk'_surjective U)
  have card : Nat.card B = p := by
    have h := imageCard le
    rw [hu,hc,pow_succ'] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) h
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp ((IsPGroup.of_card hg).to_quotient U)
  have ne : B ≠ ⊥ := fun e => hp.out.ne_one (card.symm.trans (card_eq_one.mpr e))
  have h := (PCentre.normalFixed hr B ne).2.1
  exact (eq_of_le_of_card_ge inf_le_left (card.le.trans h)).symm.le.trans inf_le_right

private def Segment (p : ℕ) (m : ℕ) (C : ℕ → Subgroup G) :=
  (∀ i ≤ m, (C i).Normal ∧ Nat.card (C i) = p^i) ∧
  ∀ i < m, C i ≤ C (i+1)

omit [Finite G] hp in
private lemma extend {m : ℕ} {C : ℕ → Subgroup G} (s : Segment p m C)
    (V : Subgroup G) (hv : V.Normal) (hc : Nat.card V = p^(m+1)) (le : C m ≤ V) :
    ∃ D : ℕ → Subgroup G, Segment p (m+1) D ∧ D (m+1) = V ∧ ∀ i ≤ m, D i = C i := by
  let D (i : ℕ) := if i ≤ m then C i else V
  have old (i : ℕ) (hi : i ≤ m) : D i = C i := by simp [D,hi]
  have new : D (m+1) = V := by simp [D]
  refine ⟨D,⟨?_,?_⟩,new,old⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · rw [new]; exact ⟨hv,hc⟩
    rw [old i (by omega)]
    exact s.1 i (by omega)
  · intro i hi
    rw [old i (by omega)]
    by_cases eq : i = m
    · subst i; rw [new]; exact le
    rw [old _ (by omega)]
    exact s.2 i (by omega)

private lemma initialSegment (hg : Nat.card G = p^n) (N : Subgroup G) [hn : N.Normal]
    (hc : Nat.card N = p^k) : ∃ C : ℕ → Subgroup G, Segment p k C ∧ C k = N := by
  induction k generalizing N with
  | zero =>
    refine ⟨fun _ => N,⟨?_,fun i hi => (Nat.not_lt_zero _ hi).elim⟩,rfl⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨hn,hc⟩
  | succ k ih =>
    obtain ⟨M,hm,le,card⟩ := below hg N hc k (by omega)
    obtain ⟨C,s,e⟩ := ih M card
    obtain ⟨D,t,d,_⟩ := extend s N hn hc (e.le.trans le)
    exact ⟨D,t,d⟩

theorem certificate (hg : Nat.card G = p^n) (N : Subgroup G) [N.Normal]
    (hc : Nat.card N = p^k) :
    (∀ j ≤ k, ∃ M : Subgroup G, M.Normal ∧ M ≤ N ∧ Nat.card M = p^j) ∧
    (∀ j, k ≤ j → j ≤ n → ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ Nat.card M = p^j) ∧
    ∃ C : ℕ → Subgroup G, C 0 = ⊥ ∧ C n = ⊤ ∧ C k = N ∧
      (∀ i ≤ n, (C i).Normal ∧ Nat.card (C i) = p^i) ∧
      ∀ i < n, C i < C (i+1) ∧
        (∀ _ : (C i).Normal, (C (i+1)).map (QuotientGroup.mk' (C i)) ≤ center (G ⧸ C i)) ∧
        ∀ x ∈ C (i+1), ∀ g : G, x⁻¹ * g⁻¹ * x * g ∈ C i := by
  refine ⟨below hg N hc,above hg N hc,?_⟩
  have div := N.card_subgroup_dvd_card
  rw [hc,hg] at div
  obtain ⟨r,hr,e⟩ := (Nat.dvd_prime_pow hp.out).mp div
  have hk : k ≤ n := (Nat.pow_right_injective hp.out.two_le e).le.trans hr
  have build (m : ℕ) (h : k ≤ m) (hm : m ≤ n) :
      ∃ C : ℕ → Subgroup G, Segment p m C ∧ C k = N := by
    induction m, h using Nat.le_induction with
    | base => exact initialSegment hg N hc
    | succ m h ih =>
      obtain ⟨C,s,e⟩ := ih (by omega)
      obtain ⟨hn,card⟩ := s.1 m le_rfl
      obtain ⟨V,hv,le,c⟩ := above hg (C m) card (m+1) (by omega) hm
      obtain ⟨D,t,_,old⟩ := extend s V hv c le
      exact ⟨D,t,(old k h).trans e⟩
  obtain ⟨C,s,e⟩ := build n hk le_rfl
  refine ⟨C,eq_bot_of_card_eq _ (by rw [(s.1 0 (by omega)).2,pow_zero]),
    eq_top_of_card_eq _ ((s.1 n le_rfl).2.trans hg.symm),e,s.1,?_⟩
  intro i hi
  obtain ⟨ni,ci⟩ := s.1 i hi.le
  obtain ⟨nj,cj⟩ := s.1 (i+1) hi
  have le := s.2 i hi
  have cent := central hg le ci cj
  refine ⟨lt_of_le_of_ne le ?_,fun _ => cent,(CentralChain.central_iff _ _).mp cent⟩
  intro he
  rw [he,cj] at ci
  exact Nat.succ_ne_self _ (Nat.pow_right_injective hp.out.two_le ci)

end Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around

