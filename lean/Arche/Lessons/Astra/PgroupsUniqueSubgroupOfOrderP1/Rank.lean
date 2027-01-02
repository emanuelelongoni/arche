import Arche.Lessons.PGroups.AbelianUniqueSubgroupOfOrderP
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Omega
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Models
import Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around

namespace Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Rank
open Subgroup Arche.Lessons.PGroups PgroupsOrderPCubed1 PgroupsOrderPSquared1
open PgroupsSubgroupsOfEveryOrder1

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

private lemma small {X : Type*} [Group X]
    (kill : ∀ x : X, x^p = 1) : ∀ x : X, orderOf x ≠ p^2 := by
  intro x e
  have d := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one (kill x))
  rw [e] at d
  nlinarith [hp.out.two_le]

/-- The two order-p subgroups meet trivially. Multiplication embeds
their product and the image has exponent p. -/
private lemma abelian {X : Type*} [CommGroup X] [Finite X] {n : ℕ} (hn : 0 < n)
    (card : Nat.card X = p^n) (nc : ¬ IsCyclic X) :
    ∃ N : Subgroup X, Nat.card N = p^2 ∧ ∀ x : X, x ∈ N → x^p = 1 := by
  classical
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := X) p
    (by rw [card];exact dvd_pow_self p hn.ne')
  let P := zpowers a
  have cp : Nat.card P = p := (Nat.card_zpowers a).trans ha
  obtain ⟨Q,cq,ne⟩ : ∃ Q : Subgroup X, Nat.card Q = p ∧ Q ≠ P := by
    by_contra! h
    exact nc ((AbelianUniqueSubgroupOfOrderP.p_th_power_map_has_kernel_of_order_p
      hp.out hn card).mp ⟨P,cp,h⟩)
  have dis : Disjoint P Q := by
    have d : Nat.card (P ⊓ Q : Subgroup X) ∣ p :=
      cq ▸ card_dvd_of_le (show P ⊓ Q ≤ Q from inf_le_right)
    rcases (Nat.dvd_prime hp.out).mp d with h|h
    · exact disjoint_iff.mpr (card_eq_one.mp h)
    · exact (ne ((eq_of_le_of_card_ge inf_le_right (cq.trans h.symm).le).symm.trans
        (eq_of_le_of_card_ge inf_le_left (cp.trans h.symm).le))).elim
  let f := MonoidHom.noncommCoprod P.subtype Q.subtype (fun x y => Commute.all _ _)
  have inj : Function.Injective f := (MonoidHom.noncommCoprod_injective _ _ _).mpr
    ⟨P.subtype_injective,Q.subtype_injective,by simpa using dis⟩
  refine ⟨f.range,?_,?_⟩
  · rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv,Nat.card_prod,cp,cq,sq]
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    have px : x^p = 1 := by rw [← cp];exact pow_card_eq_one'
    have py : y^p = 1 := by rw [← cq];exact pow_card_eq_one'
    rw [← map_pow,Prod.pow_def,px,py]
    exact map_one f

private lemma omegaGroup (odd : Odd p) (card : Nat.card G = p^3) (nc : ¬ IsCyclic G) :
    ∃ K : Subgroup G, (∀ x : G, x ∈ K ↔ x^p = 1) ∧ ∃ k ≥ 2, Nat.card K = p^k := by
  by_cases ab : ∀ x y : G, x*y = y*x
  · let _ : CommGroup G := { ‹Group G› with mul_comm := ab }
    let K := (powMonoidHom p : G →* G).ker
    obtain ⟨N,hN,kill⟩ := abelian (by decide) card nc
    have le : N ≤ K := fun x hx => kill x hx
    have dvd := K.card_subgroup_dvd_card
    rw [card] at dvd
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp.out).mp dvd
    have b := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective le)
    rw [hN,hk] at b
    exact ⟨K,fun _ => Iff.rfl,k,(Nat.pow_le_pow_iff_right hp.out.one_lt).mp b,hk⟩
  · have ne : p ≠ 2 := fun e => (by decide : ¬ Odd 2) (e ▸ odd)
    obtain ⟨_,mem,_,_,h⟩ := Omega.certificate ne card ab
    refine ⟨_,mem,?_⟩
    rcases h with h|h
    · exact ⟨3,by decide,h.1⟩
    · exact ⟨2,le_rfl,h.1⟩

private lemma bySize (odd : Odd p) (n : ℕ) (card : Nat.card G = p^n) (nc : ¬ IsCyclic G) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p^2 ∧ ∀ x : N, x^p = 1 := by
  induction n generalizing G with
  | zero =>
    rw [pow_zero] at card
    have := (Nat.card_eq_one_iff_unique.mp card).1
    exact (nc isCyclic_of_subsingleton).elim
  | succ n ih =>
    obtain ⟨r,hr,c⟩ := IsPGroup.card_center_eq_prime_pow card (Nat.succ_pos n)
    obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' (G := center G) p
      (by rw [c]; exact dvd_pow_self _ hr.ne')
    let Z := zpowers w.val
    have le : Z ≤ center G := zpowers_le.mpr w.property
    have zn := normal_of_le_center le
    have cz : Nat.card Z = p := by
      rw [Nat.card_zpowers,← hw]; exact (Subgroup.orderOf_mk _ _).symm
    let q := QuotientGroup.mk' Z
    by_cases cy : IsCyclic (G ⧸ Z)
    · let _ := commGroupOfCyclicCenterQuotient q (by rw [QuotientGroup.ker_mk'];exact le)
      obtain ⟨N,cN,pw⟩ := abelian (Nat.succ_pos n) card nc
      exact ⟨N,inferInstance,cN,fun x => Subtype.ext (pw x.val x.property)⟩
    have cq : Nat.card (G ⧸ Z) = p^n := by
      apply Nat.eq_of_mul_eq_mul_right hp.out.pos
      rw [← pow_succ,← card,Z.card_eq_card_quotient_mul_card_subgroup,cz]
    obtain ⟨B,bn,cb,kb⟩ := ih cq cy
    have nb : ¬ IsCyclic B := by
      intro hb
      obtain ⟨b,hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := B)
      exact small kb b (hb.trans cb)
    let E := B.comap q
    have ce : Nat.card E = p^3 := by
      have e := E.card_mul_index
      rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z),
        Z.card_eq_card_quotient_mul_card_subgroup,← B.card_mul_index,cz,
        mul_right_comm _ B.index] at e
      exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) e).trans
        (by rw [cb,← pow_succ])
    have ne : ¬ IsCyclic E := by
      intro he
      have m := isCyclic_of_surjective (q.subgroupMap E) (q.subgroupMap_surjective E)
      rw [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Z)] at m
      exact nb m
    obtain ⟨K,mem,k,hk,ck⟩ := omegaGroup odd ce ne
    have char : K.Characteristic := characteristic_iff_le_comap.mpr fun f x hx =>
      (mem (f x)).mpr (by rw [← map_pow,(mem _).mp hx,map_one])
    let H := K.map E.subtype
    have ch : Nat.card H = p^k := (card_map_of_injective E.subtype_injective).trans ck
    obtain ⟨N,hn,inc,cn⟩ := (Around.certificate card H ch).1 2 hk
    refine ⟨N,hn,cn,fun x => Subtype.ext ?_⟩
    obtain ⟨y,hy,e⟩ := inc x.property
    change x.val^p = 1
    rw [← e,← map_pow,(mem y).mp hy,map_one]

theorem rank (odd : Odd p) (h : IsPGroup p G) (nc : ¬ IsCyclic G) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p^2 ∧
      Nonempty (N ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  obtain ⟨n,hn⟩ := h.exists_card_eq
  obtain ⟨N,hn,cn,kill⟩ := bySize odd n hn nc
  refine ⟨N,hn,cn,(Models.largest cn).2.2.1.resolve_left ?_⟩
  intro iso
  obtain ⟨x,hx⟩ := (Models.model cn).mp iso
  exact small kill x hx

end Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Rank
