import Arche.Lessons.Next.N1Circle.Carlitz

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Beads
open Ideal UniqueFactorizationMonoid Arche.Lessons.Next.N1Circle.Carlitz

@[to_additive neighbors]
theorem neighbors_mul {G : Type*} [CommGroup G] {N : ℕ} (h : ENat.card G = N)
    (g : List G) (_hg : N ≤ g.length) :
    ∃ i j : ℕ, i < j ∧ j ≤ N ∧ ((g.take j).drop i).prod = 1 := by
  let f : Fin (N+1) → G := fun i => (g.take i.val).prod
  have H : ¬ Function.Injective f := by
    intro inj
    have H := ENat.card_le_card_of_injective inj
    rw [h,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at H
    exact (Nat.not_succ_le_self N) (by exact_mod_cast H)
  unfold Function.Injective at H
  push Not at H
  obtain ⟨i,j,e,ne⟩ := H
  have E : ∃ a b : Fin (N+1), a < b ∧ f a = f b := by
    rcases ne.lt_or_gt with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  obtain ⟨a,b,ab,eq⟩ := E
  refine ⟨a,b,ab,Nat.le_of_lt_succ b.isLt,?_⟩
  have X := congrArg List.prod (List.take_append_drop a.val (g.take b.val))
  rw [List.prod_append,List.take_take,min_eq_left (show a.val ≤ b.val from ab.le)] at X
  exact mul_left_cancel (a := (g.take a.val).prod) (by rw [mul_one,X]; exact eq.symm)

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {N : ℕ}

lemma cls_list (l : List (Ideal R)) (h : ∀ P ∈ l, Prime P) :
    cls l.prod = (l.map cls).prod := by
  induction l with
  | nil =>
    simp only [List.prod_nil,List.map_nil]
    exact (cls_eq_one_iff one_ne_zero).2 ⟨1,by simp [one_eq_top]⟩
  | cons P l ih =>
    obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp h
    have h0 : l.prod ≠ 0 := by
      simpa using prod_ne_zero' (T := (l : Multiset (Ideal R))) hl
    rw [List.prod_cons,cls_mul hp.ne_zero h0,ih hl,List.map_cons,List.prod_cons]

theorem bound (h : ENat.card (Classes R) = N) {x : R} (hx : Irreducible x)
    {T : Multiset (Ideal R)} (hp : ∀ P ∈ T, Prime P) (he : span {x} = T.prod) :
    T.card ≤ N := by
  by_contra! hlt
  have H := (step2 hp (Multiset.card_pos.mp (by omega)) he).mp hx
  let l := T.toList
  have el : (l : Multiset (Ideal R)) = T := Multiset.coe_toList _
  have len : l.length = T.card := by simp [l]
  obtain ⟨i,j,hij,hj,e⟩ := neighbors_mul h (l.map cls) (by simp [len,hlt.le])
  let u := (l.take j).drop i
  have le : (u : Multiset (Ideal R)) ≤ T := by
    rw [← el]
    exact ((List.drop_sublist i (l.take j)).trans (List.take_sublist j l)).subperm
  have c : (u : Multiset (Ideal R)).card = j-i := by
    simp [u,List.length_take, min_eq_left (show j ≤ l.length by omega)]
  have hu : ∀ P ∈ u, Prime P := fun P hP => hp P (Multiset.mem_of_le le hP)
  apply H _ le (Multiset.card_pos.mp (by omega)) (fun eq => by rw [eq] at c; omega)
  rw [Multiset.prod_coe,cls_list u hu]
  simpa [u] using e

lemma no_principal (s : Multiset R) (hs : ∀ x ∈ s, Irreducible x ∧ ¬ Prime x) :
    principalCount (span {s.prod}) = 0 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [principalCount,span_singleton_one,← one_eq_top]
  | cons x s ih =>
    obtain ⟨⟨hx,np⟩,hs⟩ := Multiset.forall_mem_cons.mp hs
    have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
    have hs0 : span {s.prod} ≠ (0 : Ideal R) := by
      simpa using fun h => (hs 0 h).1.ne_zero rfl
    have H : principalCount (span {x}) = 0 := by
      rcases irreducible_shape hx with ⟨p,o⟩ | ⟨p,_⟩
      · have c : (normalizedFactors (span {x})).card = 1 := by
          unfold principalCount at p
          unfold otherCount at o
          rw [← Multiset.filter_add_not (fun P => cls P = 1) (normalizedFactors (span {x})),
            Multiset.card_add,p,o]
        obtain ⟨P,e⟩ := Multiset.card_eq_one.mp c
        have hp : Prime P := mem_prime (I := span {x}) (by rw [e]; simp)
        have eq := prod_normalizedFactors_eq_self hx0
        rw [e,Multiset.prod_singleton] at eq
        exact (np (prime_span_singleton_iff.mp (eq ▸ hp))).elim
      · exact p
    have L := ih hs
    rw [Multiset.prod_cons,← span_singleton_mul_span_singleton]
    unfold principalCount at *
    rw [normalizedFactors_mul hx0 hs0,Multiset.filter_add,Multiset.card_add,H,L]

theorem lengths (h : ENat.card (Classes R) = N) (s t : Multiset R)
    (hs : ∀ x ∈ s, Irreducible x ∧ ¬ Prime x) (ht : ∀ y ∈ t, Irreducible y)
    (e : Associated s.prod t.prod) : 2 * t.card ≤ N * s.card := by
  classical
  have B (x : R) (hx : Irreducible x) : otherCount (span {x}) ≤ N := by
    have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      (bound h hx (fun _ hp => mem_prime hp) (prod_normalizedFactors_eq_self hx0).symm)
  obtain ⟨k,hk,_,H⟩ := count N B s (fun x hx => (hs x hx).1)
  obtain ⟨l,hl,L,_⟩ := count N B t ht
  have eq := Ideal.span_singleton_eq_span_singleton.mpr e
  rw [← eq, no_principal s hs,zero_add] at hl
  rw [← eq] at L
  rw [no_principal s hs,zero_add] at hk
  rw [hk,hl]
  exact L.trans H

theorem beads :
    (∀ (G : Type*) [AddCommGroup G] (n : ℕ), ENat.card G = n →
      ∀ g : List G, g.length = n → ∃ i j : ℕ, i < j ∧ j ≤ n ∧ ((g.take j).drop i).sum = 0) ∧
    ∀ (A : Type*) [CommRing A] [IsDedekindDomain A] (n : ℕ), ENat.card (Classes A) = n →
      (∀ a : A, Irreducible a → ∃ T : Multiset (Ideal A),
        (∀ P ∈ T, Prime P) ∧ span {a} = T.prod ∧ T.card ≤ n) ∧
      ∀ s t : Multiset A, (∀ x ∈ s, Irreducible x ∧ ¬ Prime x) → (∀ y ∈ t, Irreducible y) →
        Associated s.prod t.prod → 2 * t.card ≤ n * s.card := by
  refine ⟨fun _ _ _ h g hg => neighbors h g hg.ge,fun A _ _ n h => ⟨?_,lengths h⟩⟩
  intro a ha
  have ha0 : span {a} ≠ (0 : Ideal A) := by simpa using ha.ne_zero
  have e := (prod_normalizedFactors_eq_self ha0).symm
  exact ⟨_,fun _ hP => mem_prime hP,e,bound h ha (fun _ hP => mem_prime hP) e⟩

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Beads
