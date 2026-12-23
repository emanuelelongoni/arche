import Mathlib
noncomputable section
namespace Arche.Lessons.QuadraticIdeals.Factorisation
open Ideal
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
abbrev N (I : Ideal R) := Nat.card (R ⧸ I)

-- Inputs from nt.ideals.norm.
structure NormFacts (R : Type) [CommRing R] where
  fin : ∀ I : Ideal R, I ≠ ⊥ → Finite (R ⧸ I)
  conj : ∀ I : Ideal R, I ≠ ⊥ → ∃ B, I * B = span {(N I : R)}
  mul : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → N (I*J) = N I * N J

variable (F : NormFacts R)
include F

omit [IsDomain R] [CharZero R] in
lemma positive {I : Ideal R} (h : I ≠ ⊥) : 0 < N I := by
  let := F.fin I h
  exact Nat.card_pos

lemma cancel {I K L : Ideal R} (h : I ≠ ⊥) (e : I*K = I*L) : K = L := by
  obtain ⟨B,hB⟩ := F.conj I h
  have hn : (N I : R) ≠ 0 := Nat.cast_ne_zero.mpr (positive F h).ne'
  have eq : span {(N I : R)} * K = span {(N I : R)} * L := by
    rw [← hB, mul_right_comm, e, mul_right_comm]
  have aux (U V : Ideal R) (a : span {(N I : R)} * U = span {(N I : R)} * V) : U ≤ V := by
    intro x hx
    have m := mem_span_singleton_mul.mpr (show ∃ z ∈ U, (N I : R)*z = (N I : R)*x from ⟨x,hx,rfl⟩)
    rw [a, mem_span_singleton_mul] at m
    obtain ⟨z,hz,ez⟩ := m
    rwa [← mul_left_cancel₀ hn ez]
  exact le_antisymm (aux K L eq) (aux L K eq.symm)

lemma divide {I J : Ideal R} (h : I ≠ ⊥) (le : J ≤ I) : ∃! K, J = I*K := by
  obtain ⟨B,hB⟩ := F.conj I h
  let n : R := N I
  have sub : J*B ≤ span {n} := hB ▸ (mul_le_mul_left le B : J*B ≤ I*B)
  let K : Ideal R := { carrier := {x | n*x ∈ J*B}
                       zero_mem' := by simp
                       add_mem' := by intro x y hx hy; change n*(x+y) ∈ J*B; rw [mul_add]; exact (J*B).add_mem hx hy
                       smul_mem' := by
                         intro a x hx
                         change n*(a*x) ∈ J*B
                         rw [mul_left_comm]
                         exact (J*B).mul_mem_left a hx }
  have eq : span {n} * K = J*B := by
    refine le_antisymm (span_singleton_mul_le_iff.mpr fun x hx => hx) ?_
    intro x hx
    obtain ⟨y,hy⟩ := mem_span_singleton.mp (sub hx)
    exact mem_span_singleton_mul.mpr ⟨y,show n*y ∈ J*B by rwa [← hy],hy.symm⟩
  have hN : span {n} ≠ (⊥ : Ideal R) := by
    exact mt span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (positive F h).ne')
  have E : J = I*K := by
    apply cancel F hN
    rw [mul_left_comm (span {n}) I, eq, ← mul_assoc, mul_comm I J, mul_assoc, hB, mul_comm]
  exact ⟨K,E,fun L hL => cancel F h (hL.symm.trans E)⟩

abbrev Good (I : Ideal R) := I ≠ ⊥ ∧ I.IsPrime

lemma existence (J : Ideal R) (h : J ≠ ⊥) :
    ∃ s : Multiset (Ideal R), s.prod = J ∧ ∀ P ∈ s, Good P := by
  classical
  by_cases t : J = ⊤
  · exact ⟨0, by simp [t, Ideal.one_eq_top], by simp⟩
  let := F.fin J h
  let f := Ideal.Quotient.mk J
  let S := {P : Ideal R | J ≤ P ∧ P ≠ ⊤}
  have back (P : S) : comap f (map f P.val) = P.val := by
    rw [comap_map_of_surjective f Ideal.Quotient.mk_surjective,
      show comap f ⊥ = J from Ideal.mk_ker,sup_eq_left.mpr P.property.1]
  have finite : S.Finite := by
    apply Finite.of_injective (fun P : S => (map f P.val : Set (R ⧸ J)))
    intro P Q e
    have eq : map f P.val = map f Q.val := SetLike.coe_injective e
    exact Subtype.ext ((back P).symm.trans ((congrArg (comap f) eq).trans (back Q)))
  obtain ⟨P,⟨l,proper⟩,maxP⟩ := finite.exists_maximal ⟨J,le_rfl,t⟩
  have hP : P.IsMaximal := by
    apply Ideal.isMaximal_iff.mpr
    refine ⟨fun m => proper ((Ideal.eq_top_iff_one P).mpr m),?_⟩
    intro U x sub out mem
    by_contra no
    exact out (maxP (show U ∈ S from ⟨l.trans sub,fun e => no (e ▸ Submodule.mem_top)⟩) sub mem)
  have p := ne_bot_of_le_ne_bot h l
  obtain ⟨K,e,_⟩ := divide F p l
  have k : K ≠ ⊥ := by intro a; simp [e,a] at h
  have big : 1 < N P := by
    have pos := positive F p
    have ne : N P ≠ 1 := by
      intro one
      have := (Nat.card_eq_one_iff_unique.mp one).1
      exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)))
    omega
  have lt : N K < N J := by
    rw [e,F.mul P K p k]
    exact lt_mul_of_one_lt_left (positive F k) big
  obtain ⟨s,a,b⟩ := existence K k
  exact ⟨P ::ₘ s, by simp [a,e], by simp [Good,p,hP.isPrime]; exact b⟩
termination_by N J

lemma uniqueness (s t : Multiset (Ideal R)) (hs : ∀ P ∈ s, Good P)
    (ht : ∀ P ∈ t, Good P) (e : s.prod = t.prod) : s = t := by
  have find (P : Ideal R) (hp : P.IsPrime) (u : Multiset (Ideal R)) (l : u.prod ≤ P) :
      ∃ Q ∈ u, Q ≤ P := by
    induction u using Multiset.induction_on with
    | empty => simp [Ideal.one_eq_top,hp.ne_top] at l
    | cons a u ih =>
      rw [Multiset.prod_cons,hp.mul_le] at l
      rcases l with h|h
      · exact ⟨a,by simp,h⟩
      obtain ⟨Q,m,q⟩ := ih h
      exact ⟨Q,Multiset.mem_cons_of_mem m,q⟩
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    cases t using Multiset.induction_on with
    | empty => rfl
    | cons P u =>
      have l : (⊤ : Ideal R) ≤ P := by
        rw [← Ideal.one_eq_top, ← Multiset.prod_zero, e, Multiset.prod_cons]
        exact Ideal.mul_le_left
      exact False.elim ((ht P (by simp)).2.ne_top (top_unique l))
  | cons P s ih =>
    obtain ⟨p,hp⟩ := hs P (by simp)
    obtain ⟨Q,m,l⟩ := find P hp t (by rw [← e,Multiset.prod_cons]; exact Ideal.mul_le_left)
    obtain ⟨q,hq⟩ := ht Q m
    let := F.fin Q q
    have maxQ := Quotient.maximal_of_isField Q (Finite.isField_of_domain _)
    have E : Q = P := maxQ.eq_of_le hp.ne_top l
    subst Q
    obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem m
    simp only [Multiset.prod_cons] at e
    rw [ih u (fun _ a => hs _ (Multiset.mem_cons_of_mem a))
      (fun _ a => ht _ (Multiset.mem_cons_of_mem a)) (cancel F p e)]

/-- nt.ideals.factorisation.proof, division and unique unordered factorisation. -/
theorem factorisation (I J : Ideal R) (i : I ≠ ⊥) (j : J ≠ ⊥) :
    (J ≤ I → ∃! K, J = I*K) ∧ (∀ K L, I*K = I*L → K = L) ∧
    ∃! s : Multiset (Ideal R), s.prod = J ∧ ∀ P ∈ s, Good P := by
  obtain ⟨s,e,g⟩ := existence F J j
  exact ⟨divide F i,fun _ _ => cancel F i,s,⟨e,g⟩,
    fun t h => uniqueness F t s h.2 g (h.1.trans e.symm)⟩
end Arche.Lessons.QuadraticIdeals.Factorisation
