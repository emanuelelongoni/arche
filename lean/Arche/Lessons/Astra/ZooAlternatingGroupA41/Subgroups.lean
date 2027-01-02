import Arche.Drills.Claims.AlternatingFour
import Arche.Lessons.CertFour.PermSmall.Shared


namespace Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups

open Arche.Drills.Claims.AlternatingFour
open Arche.Lessons.CertFour.PermSmall.Shared (VA mem_VA mem_V card_VA d1 d2 d3)

theorem squares {G : Type*} [Group G] (H : Subgroup G) (hi : H.index = 2) (g : G) :
    g ^ 2 ∈ H := by
  by_cases hg : g ∈ H
  · exact H.pow_mem hg _
  have card : Nat.card (G ⧸ H) = 2 := hi
  let : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have outside (y : G) (hy : y ∉ H) : g⁻¹ * y ∈ H := by
    by_contra hn
    have lt : 2 < Nat.card (G ⧸ H) := by
      rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
      refine ⟨((1 : G) : G ⧸ H), (g : G ⧸ H), (y : G ⧸ H), ?_, ?_, ?_⟩ <;>
        rw [Ne, QuotientGroup.eq]
      · simpa using hg
      · simpa using hy
      · exact hn
    omega
  by_contra h2
  exact hg (by simpa [pow_two] using outside _ h2)


def t : Fin 3 → A4 :=
  ![d, ⟨d2, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩,
       ⟨d3, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩]

def r : Fin 4 → A4 :=
  ![⟨[1,2,3].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩,
    ⟨[0,2,3].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩,
    ⟨[0,1,3].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩, c]

def T (i : Fin 3) := Subgroup.zpowers (t i)
def P (i : Fin 4) := Subgroup.zpowers (r i)

lemma ct (i : Fin 3) : Nat.card (T i) = 2 := by
  rw [T, Nat.card_zpowers, order_two_iff]
  revert i
  decide +kernel

lemma cp (i : Fin 4) : Nat.card (P i) = 3 := by
  rw [P, Nat.card_zpowers]
  apply orderOf_eq_prime <;> revert i <;> decide +kernel

lemma mt (i : Fin 3) (g : A4) : g ∈ T i ↔ g = 1 ∨ g = t i := by
  let S : Subgroup A4 :=
    { carrier := {x | x = 1 ∨ x = t i}
      one_mem' := Or.inl rfl
      mul_mem' := by
        change ∀ {x y : A4}, x = 1 ∨ x = t i → y = 1 ∨ y = t i → x*y = 1 ∨ x*y = t i
        revert i
        decide +kernel
      inv_mem' := by
        change ∀ {x : A4}, x = 1 ∨ x = t i → x⁻¹ = 1 ∨ x⁻¹ = t i
        revert i
        decide +kernel }
  have eq : T i = S := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (show t i ∈ S from Or.inr rfl))
    change Nat.card S ≤ Nat.card (T i)
    rw [ct]
    change Nat.card {x : A4 // x = 1 ∨ x = t i} ≤ 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel
  rw [eq]
  rfl

lemma mp (i : Fin 4) (g : A4) : g ∈ P i ↔ g.val i = i := by
  let S := MulAction.stabilizer A4 i
  have eq : P i = S := by
    apply Subgroup.eq_of_le_of_card_ge
    · apply Subgroup.zpowers_le.mpr
      change (r i).val i = i
      revert i
      decide +kernel
    rw [cp]
    change Nat.card {x : A4 // x.val i = i} ≤ 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i
    decide +kernel
  rw [eq]
  rfl

lemma mv (g : A4) : g ∈ VA ↔ g ^ 2 = 1 := by
  rw [mem_VA, mem_V]
  revert g
  decide +kernel

lemma unique4 (H : Subgroup A4) (h : Nat.card H = 4) : H = VA := by
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [h, card_VA])
  intro g hg
  rw [mv]
  have dvd := H.orderOf_dvd_natCard hg
  rw [h] at dvd
  have e4 := orderOf_dvd_iff_pow_eq_one.mp dvd
  exact (show ∀ x : A4, x ^ 4 = 1 → x ^ 2 = 1 by decide +kernel) g e4

lemma exclude6 (H : Subgroup A4) (h : Nat.card H = 6) : False := by
  have m := H.card_mul_index
  rw [h, card_a4] at m
  have sq := squares H (by omega)
  have incl (g : A4) (hg : g.val.IsThreeCycle) : g ∈ H := by
    have e : g ^ 3 = 1 := Subtype.ext ((three_cycle_iff _).mp hg).1
    have e' : (g ^ 2) ^ 2 = g := by rw [← pow_mul, show 2*2 = 3+1 by rfl, pow_succ, e, one_mul]
    exact e' ▸ sq (g ^ 2)
  have le : Nat.card {g : A4 // g.val.IsThreeCycle} ≤ Nat.card H :=
    Nat.card_le_card_of_injective (fun g => (⟨g.1, incl _ g.2⟩ : H))
      fun _ _ he => Subtype.ext (congrArg (fun z : H => z.val) he)
  rw [three_cycles.1, h] at le
  omega


lemma sizes (H : Subgroup A4) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 12 := by
  have hd := H.card_subgroup_dvd_card
  rw [card_a4] at hd
  have h6 := exclude6 H
  have lim := Nat.le_of_dvd (by decide) hd
  generalize Nat.card H = n at *
  interval_cases n <;> first | exact (h6 rfl).elim | omega

lemma generators (H : Subgroup A4) (h : Nat.card H = 2 ∨ Nat.card H = 3) :
    (∃ i, H = T i) ∨ ∃ i, H = P i := by
  obtain ⟨g, hg, ne⟩ : ∃ g : A4, g ∈ H ∧ g ≠ 1 := by
    by_contra! e
    have hb : H = ⊥ := le_bot_iff.mp fun g hg => Subgroup.mem_bot.mpr (e g hg)
    have := H.eq_bot_iff_card.mp hb
    omega
  have hd := H.orderOf_dvd_natCard hg
  rcases h with h | h <;> rw [h] at hd
  · have e := orderOf_dvd_iff_pow_eq_one.mp hd
    obtain ⟨i, hi⟩ := (show ∀ x : A4, x ≠ 1 → x ^ 2 = 1 → ∃ i, x = t i by decide +kernel) g ne e
    exact .inl ⟨i, (Subgroup.eq_of_le_of_card_ge (show T i ≤ H from
      Subgroup.zpowers_le.mpr (hi ▸ hg)) (by rw [h, ct])).symm⟩
  · have e := orderOf_dvd_iff_pow_eq_one.mp hd
    obtain ⟨i, hi⟩ := (show ∀ x : A4, x ≠ 1 → x ^ 3 = 1 → ∃ i, x = r i ∨ x = (r i)⁻¹
      by decide +kernel) g ne e
    have hr : r i ∈ H := by
      rcases hi with rfl | rfl
      · exact hg
      · exact H.inv_mem_iff.mp hg
    exact .inr ⟨i, (Subgroup.eq_of_le_of_card_ge (show P i ≤ H from
      Subgroup.zpowers_le.mpr hr) (by rw [h, cp])).symm⟩

lemma casesA (H : Subgroup A4) :
    H = ⊥ ∨ H = ⊤ ∨ H = VA ∨ (∃ i, H = T i) ∨ ∃ i, H = P i := by
  rcases sizes H with h|h|h|h|h
  · exact .inl (H.eq_bot_of_card_eq h)
  · exact .inr (.inr (.inr (generators H (.inl h))))
  · exact .inr (.inr (.inr (generators H (.inr h))))
  · exact .inr (.inr (.inl (unique4 H h)))
  · exact .inr (.inl (H.eq_top_of_card_eq (h.trans card_a4.symm)))

lemma injT : Function.Injective T := by
  intro i j e
  have h : t i ∈ T j := e ▸ (mt i _).mpr (.inr rfl)
  exact (show ∀ i j, t i = 1 ∨ t i = t j → i = j by decide +kernel) i j ((mt j _).mp h)

lemma injP : Function.Injective P := by
  intro i j e
  have h : r i ∈ P j := e ▸ (show r i ∈ P i from Subgroup.mem_zpowers _)
  exact (show ∀ i j, (r i).val j = j → i = j by decide +kernel) i j ((mp j _).mp h)

lemma upper (H K : Subgroup A4) (h : H < K) :
    K = ⊤ ∨ H = ⊥ ∨ (Nat.card H = 2 ∧ K = VA) := by
  have lt : Nat.card H < Nat.card K := lt_of_not_ge fun ge =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le ge)
  have dvd := Subgroup.card_dvd_of_le h.le
  have s := sizes H
  have u := sizes K
  by_cases a : Nat.card K = 12
  · exact .inl (K.eq_top_of_card_eq (a.trans card_a4.symm))
  by_cases b : Nat.card H = 1
  · exact .inr (.inl (H.eq_bot_of_card_eq b))
  right; right
  have : Nat.card H = 2 ∧ Nat.card K = 4 := by
    rcases s with s|s|s|s|s <;> rw [s] at dvd <;> omega
  exact ⟨this.1, unique4 K this.2⟩


lemma total : Nat.card (Subgroup A4) = 10 := by
  let f : Fin 3 ⊕ Fin 4 ⊕ Fin 3 → Subgroup A4 :=
    Sum.elim T (Sum.elim P ![⊥, VA, ⊤])
  have huge : Nat.card (⊤ : Subgroup A4) = 12 := by rw [Subgroup.card_top, card_a4]
  have rest (i : Fin 3) : Nat.card (![⊥, VA, ⊤] i : Subgroup A4) = (![1,4,12] i : ℕ) := by
    fin_cases i
    · exact Subgroup.card_bot
    · exact card_VA
    · exact huge
  have inj : Function.Injective f := by
    rintro (i|i|i) (j|j|j) e
    case' inr.inr.inr.inr => fin_cases i <;> fin_cases j
    case' inr.inr.inl => fin_cases i
    case' inr.inr.inr.inl => fin_cases i
    case' inl.inr.inr => fin_cases j
    case' inr.inl.inr.inr => fin_cases j
    all_goals simp only [f, Sum.elim_inl, Sum.elim_inr] at e
    all_goals first
      | exact congrArg Sum.inl (injT e)
      | exact congrArg Sum.inr (congrArg Sum.inl (injP e))
      | rfl
      | have he := congrArg (fun H : Subgroup A4 => Nat.card H) e
        simp only [ct, cp, rest] at he
        exact absurd he (by decide)
  have sur : Function.Surjective f := by
    intro H
    rcases casesA H with rfl | rfl | rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨.inr (.inr 0), rfl⟩
    · exact ⟨.inr (.inr 2), rfl⟩
    · exact ⟨.inr (.inr 1), rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inl i), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_sum, Nat.card_sum]
  simp

lemma tv (i : Fin 3) : T i < VA := by
  have le : T i ≤ VA := Subgroup.zpowers_le.mpr ((mv _).mpr
    ((order_two_iff _).mp (by simpa only [T, Nat.card_zpowers] using ct i)).1)
  exact lt_of_le_of_ne le fun e => by have h := ct i; rw [e, card_VA] at h; contradiction

lemma maximal (H : Subgroup A4) : IsCoatom H ↔ H = VA ∨ ∃ i, H = P i := by
  constructor
  · intro hm
    rcases casesA H with rfl | rfl | h | ⟨i,rfl⟩ | h
    · have h : (⊥ : Subgroup A4) < VA := bot_lt_iff_ne_bot.mpr
        (fun e => by have := card_VA; rw [e] at this; simp at this)
      have := hm.2 _ h
      have v := card_VA
      rw [this, Subgroup.card_top, card_a4] at v
      contradiction
    · exact (hm.1 rfl).elim
    · exact .inl h
    · have := hm.2 _ (tv i)
      have v := card_VA
      rw [this, Subgroup.card_top, card_a4] at v
      contradiction
    · exact .inr h
  · intro h
    have sz : Nat.card H = 4 ∨ Nat.card H = 3 := by
      rcases h with rfl | ⟨i,rfl⟩
      · exact .inl card_VA
      · exact .inr (cp i)
    constructor
    · intro e; rw [e, Subgroup.card_top, card_a4] at sz; omega
    · intro K lt
      rcases upper H K lt with e | e | ⟨e,_⟩
      · exact e
      · rw [e] at sz; simp at sz
      · omega

theorem lattice :
    Nat.card (Subgroup A4) = 10 ∧
    (∀ H : Subgroup A4, H = ⊥ ∨ H = ⊤ ∨ H = VA ∨ (∃ i, H = T i) ∨ ∃ i, H = P i) ∧
    Function.Injective T ∧ Function.Injective P ∧ Nat.card VA = 4 ∧
    (∀ i, Nat.card (T i) = 2 ∧ T i < VA) ∧
    (∀ i, Nat.card (P i) = 3 ∧ ∀ g, g ∈ P i ↔ g.val i = i) ∧
    (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧
    (∀ H K : Subgroup A4, H < K → K = ⊤ ∨ H = ⊥ ∨ (Nat.card H = 2 ∧ K = VA)) ∧
    (∀ H : Subgroup A4, IsCoatom H ↔ H = VA ∨ ∃ i, H = P i) :=
  ⟨total, casesA, injT, injP, card_VA, fun i => ⟨ct i, tv i⟩, fun i => ⟨cp i, mp i⟩,
    exclude6, upper, maximal⟩


lemma moveP (i : Fin 4) (g : A4) :
    (P i).map (MulAut.conj g).toMonoidHom = P (g.val i) := by
  ext x
  rw [Subgroup.mem_map_equiv, mp, mp]
  change g.val.symm (x.val (g.val i)) = i ↔ _
  exact g.val.symm_apply_eq

theorem byLattice (H : Subgroup A4) : H.Normal ↔ H = ⊥ ∨ H = VA ∨ H = ⊤ := by
  constructor
  · intro hn
    rcases casesA H with e|e|e|⟨i,rfl⟩|⟨i,rfl⟩
    · exact .inl e
    · exact .inr (.inr e)
    · exact .inr (.inl e)
    · have h := hn.conj_mem (t i) (Subgroup.mem_zpowers _) c
      have move : ∀ i, ¬ (c * t i * c⁻¹ = 1 ∨ c * t i * c⁻¹ = t i) := by decide +kernel
      exact (move i ((mt i _).mp h)).elim
    · have h := (Subgroup.normal_iff_map_conj_eq.mp hn) d
      have e := injP ((moveP i d).symm.trans h)
      exact ((show ∀ j : Fin 4, d.val j ≠ j by decide +kernel) i e).elim
  · rintro (rfl|rfl|rfl)
    · infer_instance
    · apply Subgroup.normal_iff_map_conj_eq.mpr
      intro g
      apply unique4
      rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, card_VA]
    · infer_instance

lemma unionV (g : A4) : g ∈ VA ↔ g = 1 ∨ IsConj d g := by
  rw [mv, isConj_iff]
  revert g
  decide +kernel

theorem byClasses (H : Subgroup A4) : H.Normal ↔ H = ⊥ ∨ H = VA ∨ H = ⊤ := by
  constructor
  · intro hn
    have s := class_sizes.2.2 H hn
    have hd := H.card_subgroup_dvd_card
    rw [card_a4] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at s
    rcases s with h|h|h|h|h|h
    · exact .inl (H.eq_bot_of_card_eq h)
    · right; left
      apply Subgroup.eq_of_le_of_card_ge _ (by rw [h,card_VA])
      intro g hg
      by_contra ng
      have big : Nat.card {x : A4 // IsConj g x} = 4 := by
        rw [mv] at ng
        simp only [isConj_iff]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact (show ∀ z : A4, ¬ z^2 = 1 →
          (Finset.univ.filter fun x : A4 => ∃ a : A4, a * z * a⁻¹ = x).card = 4 by decide +kernel) g ng
      have incl (x : A4) (hx : IsConj g x) : x ∈ H := by
        obtain ⟨a,rfl⟩ := isConj_iff.mp hx
        exact hn.conj_mem _ hg _
      let f : {x : A4 // IsConj g x} → H := fun x => ⟨x.1,incl _ x.2⟩
      have bij := (Nat.bijective_iff_injective_and_card f).mpr
        ⟨fun _ _ he => Subtype.ext (congrArg (fun z : H => z.val) he),big.trans h.symm⟩
      obtain ⟨x,hx⟩ := bij.2 1
      have eq : x.val = 1 := congrArg (fun z : H => z.val) hx
      obtain ⟨a,ha⟩ := isConj_iff.mp x.property
      rw [eq, mul_inv_eq_one, mul_eq_left] at ha
      exact ng (ha.symm ▸ VA.one_mem)
    · rw [h] at hd; contradiction
    · rw [h] at hd; contradiction
    · rw [h] at hd; contradiction
    · exact .inr (.inr (H.eq_top_of_card_eq (h.trans card_a4.symm)))
  · rintro (rfl|rfl|rfl)
    · infer_instance
    · constructor
      intro x hx a
      rw [unionV] at hx ⊢
      rcases hx with rfl | hx
      · exact .inl (by simp)
      · exact .inr (hx.trans (isConj_iff.mpr ⟨a,rfl⟩))
    · infer_instance

end Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups
