import Mathlib
import Arche.Lessons.GroebnerBases.Buchberger

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.Algorithm
open Buchberger (BasisTest criterion normalized clearDenominators)

variable {σ K ι : Type*} [Field K] [Fintype ι]
local notation "P" => MvPolynomial σ K
variable (m : MonomialOrder σ) (g : ι → MvPolynomial σ K)
local notation "D" => fun p : P => m.toSyn (m.degree p)

variable [Finite σ]

private lemma dickson (a : ℕ → σ →₀ ℕ) :
    ∃ i j, i < j ∧ a i ≤ a j := by
  classical
  let M := Set.range a
  let F := {b | Minimal (· ∈ M) b}
  have ant : IsAntichain (· ≤ ·) F := by
    intro x hx y hy hne h
    exact hne (le_antisymm h (hy.2 hx.1 h))
  have fin := WellQuasiOrderedLE.finite_of_isAntichain ant
  have pick : ∀ b : F, ∃ i, a i = b.val := fun b => b.property.1
  choose idx hi using pick
  let _ := fin.fintype
  let j := Finset.univ.sup idx + 1
  obtain ⟨b,hb,hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ M) (a j) (Set.mem_range_self j)
  let k : F := ⟨b,hmin⟩
  exact ⟨idx k,j,Nat.lt_succ_of_le (Finset.le_sup (f := idx) (Finset.mem_univ k)),
    (hi k).le.trans hb⟩

def Remainder (G : Finset P) (f r : P) :=
  (∃ q : G → P, ∑ b, q b * b.val + r = f ∧
    ∀ b, (D) (q b * b.val) ≤ (D) f) ∧
    ∀ c ∈ r.support, ∀ b ∈ G, ¬m.degree b ≤ c

def Step (G H : Finset P) : Prop := by
  classical
  exact ∃ a ∈ G, ∃ b ∈ G, ∃ r : P, r ≠ 0 ∧ Remainder m G (normalized m a b) r ∧ H = insert r G

/-- ring.groebner.algorithm.proof, step 1. No infinite chain of additions. -/
theorem termination : ¬∃ G : ℕ → Finset P, ∀ n, Step m (G n) (G (n+1)) := by
  classical
  rintro ⟨G,h⟩
  have hx : ∀ n, ∃ r : P, r ≠ 0 ∧ (∀ b ∈ G n, ¬m.degree b ≤ m.degree r) ∧
      G (n+1) = insert r (G n) := by
    intro n
    obtain ⟨_,_,_,_,r,hn,hr,he⟩ := h n
    obtain ⟨_,red⟩ := hr
    exact ⟨r,hn,red _ (m.degree_mem_support hn),he⟩
  choose r hn hr he using hx
  have mono : Monotone G := monotone_nat_of_le_succ fun i => by
    rw [he]; exact Finset.subset_insert _ _
  obtain ⟨i,j,hij,hle⟩ := dickson (fun i => m.degree (r i))
  exact hr j (r i) (mono (Nat.succ_le_of_lt hij) (by rw [he]; simp)) hle

omit [Finite σ] in
private lemma invariant {G H : Finset P} (h : Step m G H) :
    Ideal.span (H : Set P) = Ideal.span (G : Set P) := by
  classical
  obtain ⟨a,ha,b,hb,r,hn,hr,rfl⟩ := h
  obtain ⟨⟨q,he,_⟩,_⟩ := hr
  have hs : normalized m a b ∈ Ideal.span (G : Set P) := by
    unfold normalized
    exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ha))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span hb))
  have hr' : r ∈ Ideal.span (G : Set P) := by
    rw [eq_sub_of_add_eq' he]
    exact sub_mem hs (Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span i.property))
  rw [Finset.coe_insert, Ideal.span_insert, sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr'))]

omit [Finite σ] in
private lemma divide (H : Finset P) (nz : ∀ b ∈ H, b ≠ 0) (f : P) :
    ∃ r, Remainder m H f r := by
  classical
  obtain ⟨q,r,h,bd,red⟩ := m.div (b := fun i : H => i.val)
    (fun i => m.isUnit_leadingCoeff.mpr (nz i i.property)) f
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [smul_eq_mul] at h
  exact ⟨r,⟨q,h.symm,fun i => by rw [mul_comm]; exact bd i⟩,fun c hc b hb => red c hc ⟨b,hb⟩⟩

omit [Finite σ] in
/-- ring.groebner.algorithm.proof, step 2. At any reachable stopping state,
each choice of zero pair remainders yields a basis and a membership test. -/
theorem result (G H : Finset P) (nz : ∀ b ∈ G, b ≠ 0) (run : Relation.ReflTransGen (Step m) G H)
    (stop : ∀ a ∈ H, ∀ b ∈ H, Remainder m H (normalized m a b) 0) :
    Ideal.span (H : Set P) = Ideal.span (G : Set P) ∧
    BasisTest m (fun b : H => b.val) ∧
    (∀ f, ∃ r, Remainder m H f r) ∧
    ∀ f r, Remainder m H f r → (f ∈ Ideal.span (G : Set P) ↔ r = 0) := by
  classical
  have eq : Ideal.span (H : Set P) = Ideal.span (G : Set P) := by
    clear stop
    induction run with
    | refl => rfl
    | tail _ h ih => exact (invariant m h).trans ih
  have basis : BasisTest m (fun b : H => b.val) := by
    apply criterion
    intro i j
    obtain ⟨⟨q,h,hb⟩,_⟩ := stop i i.property j j.property
    apply clearDenominators
    exact ⟨q,by simpa using h,hb⟩
  have nz' : ∀ b ∈ H, b ≠ 0 := by
    clear stop eq basis
    induction run with
    | refl => exact nz
    | tail _ h ih =>
      obtain ⟨_,_,_,_,r,hn,_,rfl⟩ := h
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hn
      · exact ih b hb
  refine ⟨eq,basis,divide m H nz',?_⟩
  rw [← eq]
  intro f r h
  have ran : Set.range (fun b : H => b.val) = (H : Set P) := by ext; simp
  obtain ⟨⟨q,hq,_⟩,red⟩ := h
  have hsum : ∑ b, q b * b.val ∈ Ideal.span (H : Set P) :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span i.property)
  constructor
  · intro hf
    have hr : r ∈ Ideal.span (Set.range (fun b : H => b.val)) := by
      rw [ran,eq_sub_of_add_eq' hq]
      exact sub_mem hf hsum
    by_contra hn
    obtain ⟨i,hi⟩ := basis r hr hn
    exact red _ (m.degree_mem_support hn) i i.property hi
  · rintro rfl
    rwa [← hq,add_zero]

/-- ring.groebner.algorithm.proof. Termination and correctness for any run. -/
theorem algorithm :
    (¬∃ G : ℕ → Finset P, ∀ n, Step m (G n) (G (n+1))) ∧
    ∀ G H : Finset P, (∀ b ∈ G, b ≠ 0) → Relation.ReflTransGen (Step m) G H →
    (∀ a ∈ H, ∀ b ∈ H, Remainder m H (normalized m a b) 0) →
    Ideal.span (H : Set P) = Ideal.span (G : Set P) ∧
    BasisTest m (fun b : H => b.val) ∧
    (∀ f, ∃ r, Remainder m H f r) ∧
    ∀ f r, Remainder m H f r → (f ∈ Ideal.span (G : Set P) ↔ r = 0) :=
  ⟨termination m,result m⟩
