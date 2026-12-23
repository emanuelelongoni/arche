import Arche.Lessons.Morse.Inequalities
import Arche.Lessons.Simplicial.Components

/-! Lemmas for the examples of acyclic matchings: a criterion for acyclic matchings, the Euler
characteristic as a number of simplices, and the homology in dimension 0. -/
noncomputable section
namespace Arche.Lessons.Morse.Paths
open Relation Matching Finset
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Parts Vertex edge)
open Arche.Lessons.Morse.OneSimplex (betti)
open Arche.Lessons.Morse.Inequalities (critical inequalities)

variable {V : Type} [Finite V] {K : Complex V}

section acyclic
variable (M : SimplexMatching K) (f : Finset V → ℕ)

/-- `x` is the smaller member of a pair. -/
def Low (x : Finset V) : Prop := ∃ t, (x,t) ∈ M.pairs

open Classical in
/-- The dimension of the larger member of the pair of `x`, or of `x` itself (plus one). -/
def level (x : Finset V) : ℕ := x.card + if Low M x then 1 else 0

open Classical in
/-- The position of `x` among the simplices of the same level. -/
def key (B : ℕ) (x : Finset V) : ℕ :=
  if h : ∃ p ∈ M.pairs, x = p.1 ∨ x = p.2 then 2 * f h.choose.1 + if Low M x then 1 else 0
  else 2 * B + 2

variable {M f} {B : ℕ} {p : Finset V × Finset V}

open Classical in
lemma keyOf (hp : p ∈ M.pairs) {x : Finset V} (hx : x = p.1 ∨ x = p.2) :
    key M f B x = 2 * f p.1 + if Low M x then 1 else 0 := by
  have h : ∃ p ∈ M.pairs, x = p.1 ∨ x = p.2 := ⟨p,hp,hx⟩
  rw [key,dite_eq_left h]
  have e : h.choose = p := by
    by_contra ne
    have d := M.disjoint _ h.choose_spec.1 _ hp ne
    rcases h.choose_spec.2 with a | a <;> rcases hx with b | b <;> rw [a] at b
    · exact d.1 b
    · exact d.2.1 b
    · exact d.2.2.1 b
    · exact d.2.2.2 b
  rw [e]

lemma lowOf (hp : p ∈ M.pairs) : Low M p.1 := ⟨p.2,hp⟩
lemma highOf (hp : p ∈ M.pairs) : ¬ Low M p.2 := fun ⟨_,h⟩ => M.notBoth (s := p.1) hp h

/-- In a closed path along arrows the dimensions alternate between two consecutive numbers, so it
passes through pairs of one dimension. If a function decreases from each of these pairs to the next
one, there is no closed path. -/
lemma acyclicOf (h : ∀ p ∈ M.pairs, ∀ q ∈ M.pairs, p ≠ q → p.1.card = q.1.card → q.1 ⊆ p.2 →
    f q.1 < f p.1) : M.Acyclic := by
  obtain ⟨B,hB⟩ : ∃ B, ∀ x, f x ≤ B := by
    obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
    exact ⟨B,fun x => hB ⟨x,rfl⟩⟩
  have small (x : Finset V) : key M f B x < 2 * B + 3 := by
    unfold key
    split
    · next g =>
      have := hB g.choose.1
      split <;> omega
    · omega
  let g (x : Finset V) : ℕ := level M x * (2 * B + 3) + key M f B x
  have down (x y : Finset V) (a : M.Arrow x y) : g y < g x := by
    suffices s : level M y < level M x ∨ level M y = level M x ∧ key M f B y < key M f B x by
      rcases s with s | ⟨s,t⟩
      · have := Nat.mul_le_mul_right (2 * B + 3) (Nat.succ_le_iff.mpr s)
        have := small y
        have e : (level M y).succ * (2 * B + 3) = level M y * (2 * B + 3) + (2 * B + 3) := Nat.succ_mul _ _
        change level M y * _ + _ < level M x * _ + _
        omega
      · change level M y * _ + _ < level M x * _ + _
        rw [s]; omega
    rcases a with ⟨_,_,u,no⟩ | p
    · have c := u.2
      by_cases hy : Low M y
      · by_cases hx : Low M x
        · left; simp only [level,hx,hy,ite_true]; omega
        · right
          refine ⟨by simp only [level,hx,hy,ite_true,ite_false]; omega,?_⟩
          obtain ⟨t,q⟩ := hy
          rw [keyOf q (.inl rfl),ite_eq_left (lowOf q)]
          by_cases hp : ∃ p ∈ M.pairs, x = p.1 ∨ x = p.2
          · obtain ⟨p,hp,e⟩ := hp
            rw [keyOf hp e]
            obtain rfl : x = p.2 := e.resolve_left fun e => hx (e ▸ lowOf hp)
            have := h p hp _ q (fun e => no (e ▸ hp)) (by have := (M.under _ hp).2; simp only; omega) u.1
            simp only at this ⊢
            omega
          · rw [key,dite_eq_right hp]
            have := hB y
            simp only
            omega
      · left
        simp only [level,hy,ite_false]
        omega
    · right
      have c := (M.under _ p).2
      have a := lowOf p
      have b := highOf p
      refine ⟨by simp only [level]; rw [ite_eq_left a,ite_eq_right b]; exact c,?_⟩
      rw [keyOf p (.inl rfl),keyOf p (.inr rfl),ite_eq_left a,ite_eq_right b]
      omega
  intro x hx
  have (y : Finset V) (hy : TransGen M.Arrow x y) : g y < g x := by
    induction hy with
    | single a => exact down _ _ a
    | tail _ a ih => exact (down _ _ a).trans ih
  exact (this x hx).false
end acyclic

/-- The Euler characteristic, the alternating number of the simplices. -/
def chi (K : Complex V) : ℤ := ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * Nat.card (Face K (n+1))

/-- `K` is connected: it has a vertex, and one can go from each vertex to each other one along edges
of `K`. -/
def Connected (K : Complex V) : Prop :=
  Nonempty (Vertex K) ∧ ∀ a b : Vertex K, EqvGen (fun a b => a ≠ b ∧ ∃ s ∈ K.faces, s.card = 2 ∧
    a.val ∈ s ∧ b.val ∈ s) a b

lemma edgeIff [DecidableEq V] (a b : Vertex K) : (a ≠ b ∧ ∃ s ∈ K.faces, s.card = 2 ∧ a.val ∈ s ∧ b.val ∈ s) ↔
    edge K a b := by
  refine and_congr_right fun ne => ⟨?_,fun h => ⟨_,h,?_,by simp,by simp⟩⟩
  · rintro ⟨s,hs,_,ha,hb⟩
    exact K.down hs (by intro x; simp; rintro (rfl | rfl) <;> assumption)
  · exact card_pair (Subtype.coe_injective.ne ne)

lemma connectedIff [DecidableEq V] : Connected K ↔ Nat.card (Parts (edge K)) = 1 := by
  have e : (fun a b : Vertex K => a ≠ b ∧ ∃ s ∈ K.faces, s.card = 2 ∧ a.val ∈ s ∧ b.val ∈ s) =
    edge K := by funext a b; exact propext (edgeIff a b)
  rw [Connected,e,Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨⟨a⟩,h⟩
    refine ⟨⟨fun x y => ?_⟩,⟨Quotient.mk _ a⟩⟩
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact Quotient.sound (h _ _)
  · rintro ⟨h,⟨x⟩⟩
    exact ⟨⟨x.out⟩,fun a b => Quotient.exact (s := EqvGen.setoid (edge K)) (Subsingleton.elim _ _)⟩

section homology
variable [LinearOrder V] (R : Type) [Field R]

/-- `b_0` is the number of the components (top.simplicial.components). -/
lemma bettiZero (K : Complex V) : betti R K 0 = Nat.card (Parts (edge K)) :=
  (Simplicial.Components.certificate R K).2 inferInstance

lemma connectedBetti : Connected K ↔ betti R K 0 = 1 := by rw [bettiZero,connectedIff]

/-- The part of Morse's inequalities on `χ`, with `χ` as the number of simplices. -/
lemma sumCritical (M : SimplexMatching K) (hM : M.Acyclic) :
    ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * critical M n = chi K := by
  obtain ⟨_,_,_,a,b⟩ := inequalities ℚ K M hM
  rw [a,b,chi]

omit [Finite V] [LinearOrder V] in
/-- If there are no simplices of a dimension larger than 2, the sum has three terms. -/
lemma three (a : ℕ → ℕ) (h : ∀ n, 3 ≤ n → a n = 0) (g : ∀ n, Nat.card V ≤ n → a n = 0) :
    ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * a n = a 0 - a 1 + a 2 := by
  have e : ∑ n ∈ range (Nat.card V), (-1 : ℤ)^n * a n = ∑ n ∈ range 3, (-1 : ℤ)^n * a n := by
    rcases le_total (Nat.card V) 3 with c | c
    · refine sum_subset (range_subset_range.mpr c) fun n _ hn => ?_
      rw [g n (by simpa using hn)]; simp
    · refine (sum_subset (range_subset_range.mpr c) fun n _ hn => ?_).symm
      rw [h n (by simpa using hn)]; simp
  rw [e]
  simp [sum_range_succ]
  ring
end homology

end Arche.Lessons.Morse.Paths
