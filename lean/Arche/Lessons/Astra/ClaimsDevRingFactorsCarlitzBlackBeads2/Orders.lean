import Arche.Lessons.Next.N1Circle.Carlitz

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Orders

open Ideal UniqueFactorizationMonoid Arche.Lessons.Next.N1Circle.Carlitz

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private theorem classProd {T : Multiset (Ideal R)} (hp : ∀ P ∈ T, Prime P) :
    cls T.prod = (T.map cls).prod := by
  induction T using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero, Multiset.map_zero, show cls (1 : Ideal R) = 1 from
      (cls_eq_one_iff one_ne_zero).2 ⟨1, by simp [one_eq_top]⟩]
  | cons P T ih =>
    obtain ⟨hP,hT⟩ := Multiset.forall_mem_cons.mp hp
    rw [Multiset.prod_cons, cls_mul hP.ne_zero (prod_ne_zero' hT), ih hT,
      Multiset.map_cons, Multiset.prod_cons]

/-- The five lists in order. The ideals in a repeated class need not coincide. -/
theorem isItIrreducible (c : Classes R) (hc : orderOf c = 4) (x : R)
    (P Q S T : Ideal R) :
    (Prime P → Prime Q → cls P = c → cls Q = c^3 → span {x} = P*Q → Irreducible x) ∧
    (Prime P → Prime Q → Prime S → Prime T → cls P = c^2 → cls Q = c^2 →
      cls S = c → cls T = c^3 → span {x} = P*Q*S*T → ¬ Irreducible x) ∧
    (Prime P → Prime Q → Prime S → cls P = c → cls Q = c → cls S = c^2 →
      span {x} = P*Q*S → Irreducible x) ∧
    (Prime P → Prime Q → Prime S → Prime T → cls P = c → cls Q = c →
      cls S = c → cls T = c → span {x} = P*Q*S*T → Irreducible x) ∧
    (Prime P → Prime Q → cls P = 1 → cls Q = 1 → span {x} = P*Q → ¬ Irreducible x) := by
  have c1 : c ≠ 1 := by intro e; rw [e, orderOf_one] at hc; omega
  have c2 : c^2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have c3 : c^3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q u v h
    exact irreducible_of_card_le (T := {P,Q}) (by simp [p,q]) (by simp) (by simp)
      (by simp [u,v,c1,c3]) (by simpa using h)
  · intro p q s t u v _ _ h hx
    have H := (step2 (T := ({P,Q} : Multiset (Ideal R)) + {S,T})
      (by simp [p,q,s,t]) (by simp) (a := x) (by rw [h, Multiset.prod_add]; simp [mul_assoc])).mp hx
    apply H {P,Q} (Multiset.le_add_right _ _) (by simp)
    · intro e; have := congrArg Multiset.card e; simp at this
    · simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
        cls_mul p.ne_zero q.ne_zero, u, v, ← pow_add]
      change c^4 = 1
      rw [← hc, pow_orderOf_eq_one]
  · intro p q s u v w h
    exact irreducible_of_card_le (T := {P,Q,S}) (by simp [p,q,s]) (by simp) (by simp)
      (by simp [u,v,w,c1,c2]) (by simp [h,mul_assoc])
  · intro p q s t u v w z h
    let L : Multiset (Ideal R) := {P,Q,S,T}
    have hp : ∀ I ∈ L, Prime I := by simp [L,p,q,s,t]
    refine (step2 hp (by simp [L]) (by simp [L,h,mul_assoc])).mpr ?_
    intro U hU h0 hne
    have he : U.map cls = Multiset.replicate U.card c := by
      have ei : L.map cls = Multiset.replicate 4 c := by
        simp [L,u,v,w,z,Multiset.replicate_succ]
      obtain ⟨k, -, ek⟩ := Multiset.le_replicate_iff.mp
        (show U.map cls ≤ Multiset.replicate 4 c by rw [← ei]; exact Multiset.map_le_map hU)
      have := congrArg Multiset.card ek
      simp only [Multiset.card_map, Multiset.card_replicate] at this
      rwa [this]
    rw [classProd (fun I hi => hp I (Multiset.mem_of_le hU hi)), he, Multiset.prod_replicate]
    apply pow_ne_one_of_lt_orderOf (Multiset.card_pos.mpr h0).ne'
    rw [hc]
    simpa [L] using Multiset.card_lt_card (lt_of_le_of_ne hU hne)
  · intro p q u _ h hx
    have H := (step2 (T := ({P} : Multiset (Ideal R)) + {Q})
      (by simp [p,q]) (by simp) (a := x) (by simpa using h)).mp hx
    apply H {P} (Multiset.le_add_right _ _) (by simp)
    · intro e; have := congrArg Multiset.card e; simp at this
    · simpa using u

omit [IsDedekindDomain R] in
private theorem single (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x)
    (hi : Irreducible s.prod) : s.card = 1 := by
  induction s using Multiset.induction_on with
  | empty => exact (hi.not_isUnit (by simp)).elim
  | cons x t _ =>
    rw [Multiset.prod_cons] at hi
    have hu := (hi.isUnit_or_isUnit rfl).resolve_left (hs x (by simp)).not_isUnit
    have : t = 0 := by
      by_contra ht
      obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero ht
      exact (hs y (by simp [hy])).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hy) hu)
    simp [this]

/-- If one factor avoids Q it must take all six copies of P. -/
private theorem avoids {P Q : Ideal R} (p : Prime P) (q : Prime Q)
    (a b : R) (ha : Irreducible a) (hb : Irreducible b)
    (ea : span {a} = P^6) (eb : span {b} = Q^6)
    (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x) (h : span {s.prod} = P^6*Q^6)
    (x : R) (hx : x ∈ s) (hn : ¬ Q ∣ span {x}) : s.card = 2 := by
  have hd : span {x} ∣ P^6*Q^6 := by
    rw [← h, span_singleton_dvd_span_singleton_iff_dvd]
    exact Multiset.dvd_prod hx
  have hxa : x ∣ a := by
    rw [← span_singleton_dvd_span_singleton_iff_dvd, ea]
    exact (q.irreducible.isRelPrime_iff_not_dvd.mpr hn).symm.pow_right.dvd_of_dvd_mul_right hd
  have ex := (span_singleton_eq_span_singleton.mpr
    ((hs x hx).associated_of_dvd ha hxa)).trans ea
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.prod_cons, ← span_singleton_mul_span_singleton, ex] at h
  have ht := mul_left_cancel₀ (pow_ne_zero 6 p.ne_zero) h
  have hi := (span_singleton_eq_span_singleton.mp (eb.trans ht.symm)).irreducible hb
  rw [Multiset.card_cons, single t (Multiset.forall_mem_cons.mp hs).2 hi]

omit [IsDedekindDomain R] in
private theorem pairs {P Q : Ideal R} (s : Multiset R)
    (hs : ∀ x ∈ s, span {x} = P*Q) : span {s.prod} = (P*Q)^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [one_eq_top]
  | cons x t ih =>
    rw [Multiset.prod_cons, ← span_singleton_mul_span_singleton, hs x (by simp),
      ih (Multiset.forall_mem_cons.mp hs).2, Multiset.card_cons, pow_succ']

/-- Absorb the unit in the first factor to obtain exact equality of products. -/
private theorem realize {d x : R} {s : Multiset R} (hx : Irreducible x)
    (hs : ∀ y ∈ s, Irreducible y) (e : span {x*s.prod} = span {d}) :
    ∃ t : Multiset R, t.prod = d ∧ (∀ y ∈ t, Irreducible y) ∧ t.card = s.card + 1 := by
  obtain ⟨u,hu⟩ := span_singleton_eq_span_singleton.mp e
  refine ⟨(x*u) ::ₘ s, ?_, Multiset.forall_mem_cons.mpr
    ⟨(associated_mul_unit_right x u u.isUnit).irreducible hx, hs⟩, by simp⟩
  rw [Multiset.prod_cons, ← hu]; ring

/-- Exactly the two lengths, with no intermediate possibility. -/
theorem lengthsFromOrder (P Q : Ideal R) (p : Prime P) (q : Prime Q)
    (hp : orderOf (cls P) = 6) (hq : cls Q = (cls P)⁻¹)
    (d : R) (hd : span {d} = P^6*Q^6) (k : ℕ) :
    (∃ s : Multiset R, s.prod = d ∧ (∀ x ∈ s, Irreducible x) ∧ s.card = k) ↔
      k = 2 ∨ k = 6 := by
  have hn : cls P ≠ 1 := by intro e; rw [e, orderOf_one] at hp; omega
  have rel : IsRelPrime P Q := by
    apply p.irreducible.isRelPrime_iff_not_dvd.mpr
    intro e
    have ep := associated_iff_eq.mp (p.irreducible.associated_of_dvd q.irreducible e)
    have h2 : cls P ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [show cls P = (cls P)⁻¹ from (congrArg cls ep).trans hq]
      exact mul_inv_cancel _
    exact pow_ne_one_of_lt_orderOf (by decide : 2 ≠ 0) (by omega : 2 < orderOf (cls P)) h2
  obtain ⟨a,ha,ea⟩ := power p hp (by decide)
  obtain ⟨b,hb,eb⟩ := power q (m := 6) (by rw [hq, orderOf_inv, hp]) (by decide)
  obtain ⟨g,hg,eg⟩ := pair p q (by rw [hq, mul_inv_cancel]) hn
  constructor
  · rintro ⟨s,rfl,hs,rfl⟩
    by_cases h : s.card = 2
    · exact Or.inl h
    right
    have all (x : R) (hx : x ∈ s) : span {x} = P*Q := by
      have u : Q ∣ span {x} := by
        by_contra hu
        exact h (avoids p q a b ha hb ea eb s hs hd x hx hu)
      have v : P ∣ span {x} := by
        by_contra hv
        exact h (avoids q p b a hb ha eb ea s hs (hd.trans (mul_comm _ _)) x hx hv)
      have hgd : g ∣ x := by
        rw [← span_singleton_dvd_span_singleton_iff_dvd, eg]
        exact rel.mul_dvd v u
      exact (span_singleton_eq_span_singleton.mpr
        (hg.associated_of_dvd (hs x hx) hgd).symm).trans eg
    have nu : ¬ IsUnit (P*Q) := fun hu => p.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right _ _) hu)
    apply pow_injective_of_not_isUnit nu (mul_ne_zero p.ne_zero q.ne_zero)
    change (P*Q)^s.card = (P*Q)^6
    rw [← pairs s all, hd, mul_pow]
  · rintro (rfl | rfl)
    · simpa using realize (d := d) (s := {b}) ha (by simp [hb]) (by
        rw [Multiset.prod_singleton, ← span_singleton_mul_span_singleton, ea, eb, hd])
    · simpa using realize (d := d) (s := Multiset.replicate 5 g) hg
        (fun y hy => Multiset.eq_of_mem_replicate hy ▸ hg) (by
          rw [Multiset.prod_replicate, ← pow_succ', ← span_singleton_pow, eg, mul_pow, hd])

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Orders
