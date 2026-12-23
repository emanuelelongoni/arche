import Mathlib
import Arche.Lessons.Graphs.Basic
import Arche.Lessons.Graphs.Genus

open Equiv Equiv.Perm Finset SimpleGraph Arche.Lessons.Graphs.Genus
namespace Arche.Lessons.Graphs.KFive
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Rotation (p : Perm G.Dart) : Prop :=
  ∀ x y, p.SameCycle x y ↔ x.fst = y.fst

def reversal : Perm G.Dart := Dart.symm_involutive.toPerm _

def TriangleFree : Prop := ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x

lemma faceLength (p : Perm G.Dart) (rot : Rotation G p) (deg : ∀ v, 2 ≤ G.degree v)
    (x : G.Dart) :
    3 ≤ (orbitSet (p * reversal G) x).card ∧
    (TriangleFree G → 4 ≤ (orbitSet (p * reversal G) x).card) := by
  let f := p * reversal G
  have next (u : G.Dart) : (f u).fst = u.snd :=
    (rot _ _).mp (SameCycle.refl p (reversal G u)).apply_left
  have one (u : G.Dart) : f u ≠ u :=
    fun e => u.fst_ne_snd (by simpa [e] using next u)
  have two (u : G.Dart) : f (f u) ≠ u := by
    intro e
    have rev : f u = u.symm := by
      apply Dart.ext
      exact Prod.ext (next u) ((next (f u)).symm.trans (congrArg (fun d => d.fst) e))
    have fix : p u.symm = u.symm := rev
    have sub : (univ.filter fun d : G.Dart => d.fst = u.symm.fst) ⊆ {u.symm} := by
      intro d hd
      have h := (rot u.symm d).mpr (mem_filter.mp hd).2.symm
      obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
      clear h hd
      rw [mem_singleton]
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ',Perm.mul_apply,ih,fix]
    have sm := card_le_card sub
    rw [dart_fst_fiber_card_eq_degree,card_singleton] at sm
    have := deg u.symm.fst
    omega
  have three : ({f (f x), f x, x} : Finset G.Dart) ⊆ orbitSet f x := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> simp [orbitSet,same,SameCycle.refl]
  have count : ({f (f x), f x, x} : Finset G.Dart).card = 3 := by
    simp [one,two]
  refine ⟨count ▸ card_le_card three, fun free => ?_⟩
  have long : f (f (f x)) ≠ x := by
    intro e
    have step (u : G.Dart) : G.Adj u.fst (f u).fst := by rw [next]; exact u.adj
    exact free _ _ _ (step x) (step (f x)) (by simpa only [e] using step (f (f x)))
  have four : insert (f (f (f x))) {f (f x), f x, x} ⊆ orbitSet f x :=
    insert_subset (by simp [orbitSet,same,SameCycle.refl]) three
  have big := card_le_card four
  rw [card_insert_of_notMem (by simp [one,two,long]),count] at big
  exact big

def PositiveGenus : Prop := ∀ p : Perm G.Dart, Rotation G p →
    TransitivePair p (reversal G) → ∃ g : ℕ, 1 ≤ g ∧
      (z p : ℤ) - z (reversal G) + z (p * reversal G) = 2-2*(g:ℤ)

lemma obstruction (data : (Fintype.card V = 5 ∧ G.IsRegularOfDegree 4) ∨
    (Fintype.card V = 6 ∧ G.IsRegularOfDegree 3 ∧ TriangleFree G)) :
    PositiveGenus G := by
  intro p rot conn
  let q := reversal G
  have sq : q^2 = 1 := by
    ext d : 1
    rw [pow_two,Perm.mul_apply]
    exact Dart.symm_symm d
  have free : ∀ d, q d ≠ d := Dart.symm_ne
  have reg : ∃ k, G.IsRegularOfDegree k ∧ 2 ≤ k ∧ 0 < Fintype.card V := by
    rcases data with ⟨n,h⟩|⟨n,h,_⟩
    · exact ⟨4,h,by decide,by omega⟩
    · exact ⟨3,h,by decide,by omega⟩
  obtain ⟨k,r,lo,n⟩ := reg
  have darts : Fintype.card G.Dart = Fintype.card V * k := by
    rw [dart_card_eq_sum_degrees]; simp [show ∀ x, G.degree x = k from r]
  have : Nonempty G.Dart := Fintype.card_pos_iff.mp (by rw [darts]; exact Nat.mul_pos n (by omega))
  have vertices : z p = Fintype.card V := by
    have s := orbitSum p
    rw [sum_eq_card_nsmul (b := k) (fun b hb => by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      simp only [same,show ∀ x y, p.SameCycle x y ↔ x.fst = y.fst from rot]
      rw [dart_fst_fiber_card_eq_degree,r])] at s
    rw [smul_eq_mul] at s
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (s.symm.trans darts)
  have deg (v) : 2 ≤ G.degree v := by rw [r]; exact lo
  have bound (m : ℕ) (hm : m = 3 ∨ m = 4 ∧ TriangleFree G) :
      z (p*q)*m ≤ Fintype.card G.Dart := by
    rw [orbitSum (p*q)]
    unfold z num
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    have len := faceLength G p rot deg x
    rcases hm with rfl|⟨rfl,h⟩
    · exact len.1
    · exact len.2 h
  have edges := pairs q sq free
  obtain ⟨g,eq⟩ := (genus p q conn).2 sq free
  refine ⟨g,?_,eq⟩
  rcases data with ⟨v,h⟩|⟨v,h,t⟩
  · have total : Fintype.card G.Dart = 20 := by
      rw [dart_card_eq_sum_degrees]; simp [show ∀ x, G.degree x = 4 from h,v]
    have := bound 3 (Or.inl rfl)
    omega
  · have total : Fintype.card G.Dart = 18 := by
      rw [dart_card_eq_sum_degrees]; simp [show ∀ x, G.degree x = 3 from h,v]
    have := bound 4 (Or.inr ⟨rfl,t⟩)
    omega

/-- comb.graphs.k5.proof for either complete adjacency on five vertices or
opposite-colour adjacency on two classes of three vertices. -/
theorem kFive (shape : (Fintype.card V = 5 ∧ ∀ x y, G.Adj x y ↔ x ≠ y) ∨
    (∃ c : V → Bool, (∀ b, (univ.filter fun x => c x = b).card = 3) ∧
      ∀ x y, G.Adj x y ↔ c x ≠ c y)) : PositiveGenus G := by
  apply obstruction
  rcases shape with ⟨n,h⟩|⟨c,size,h⟩
  · left
    refine ⟨n,fun x => ?_⟩
    have e : G.neighborFinset x = univ.erase x := by ext y; simp [h,ne_comm]
    rw [← card_neighborFinset_eq_degree,e]; simp [n]
  right
  refine ⟨?_,fun x => ?_,?_⟩
  · have a := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => c x = true)
    simp [size] at a
    omega
  · have e : G.neighborFinset x = univ.filter fun y => c y = !(c x) := by
      ext y
      simp only [mem_neighborFinset,h,mem_filter,mem_univ,true_and]
      cases c x <;> cases c y <;> decide
    rw [← card_neighborFinset_eq_degree,e,size]
  · intro x y w
    simp only [h]
    cases c x <;> cases c y <;> cases c w <;> decide
end Arche.Lessons.Graphs.KFive
