import Mathlib
import Arche.Lessons.Convex.Extreme

open Matrix Filter Topology
namespace Arche.Lessons.Convex.Birkhoff
open Extreme

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "D" => (doublyStochastic ℝ n : Set (Matrix n n ℝ))

-- Step 1
private lemma compactD : IsCompact D := by
  let B : Set (n → n → ℝ) := Set.Icc 0 (fun _ _ => 1)
  have box : IsCompact (Matrix.of '' B) := isCompact_Icc.image continuous_id.matrixOf
  apply box.of_isClosed_subset
  · have eq : D = (⋂ i, ⋂ j, {M : Matrix n n ℝ | 0 ≤ M i j}) ∩
        (⋂ i, {M : Matrix n n ℝ | ∑ j, M i j = 1}) ∩
        (⋂ j, {M : Matrix n n ℝ | ∑ i, M i j = 1}) := by
      ext M
      simp [mem_doublyStochastic_iff_sum, and_assoc]
    rw [eq]
    exact ((isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (continuous_id.matrix_elem i j)).inter
      (isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun j _ =>
        continuous_id.matrix_elem i j) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ =>
        continuous_id.matrix_elem i j) continuous_const)
  · intro M h
    exact ⟨fun i j => M i j, ⟨fun _ _ => nonneg_of_mem_doublyStochastic h,
      fun _ _ => le_one_of_mem_doublyStochastic h⟩, rfl⟩

private lemma pairBound {f : n → ℝ} (nn : ∀ i, 0 ≤ f i) (s : ∑ i, f i = 1)
    {i j : n} (ne : i ≠ j) : f i + f j ≤ 1 := by
  rw [← Finset.sum_pair ne, ← s]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => nn k

private lemma another {f : n → ℝ} (nn : ∀ i, 0 ≤ f i) (s : ∑ i, f i = 1)
    (i : n) (h : 0 < f i ∧ f i < 1) : ∃ j, j ≠ i ∧ 0 < f j ∧ f j < 1 := by
  by_contra! no
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by
    have := pairBound nn s ne
    exact le_antisymm (le_of_not_gt fun p => by linarith [no j ne p,h.1]) (nn j))] at s
  exact h.2.ne s

-- A cycle lists the two places (r k,c k), (r k,c (k+1)) in each visited row.
private def Cycle (R : n → n → Prop) : Prop :=
  ∃ (d : ℕ) (r c : ℕ → n), 2 ≤ d ∧ c d = c 0 ∧
    (∀ i < d, ∀ j < d, r i = r j → i = j) ∧
    (∀ i < d, ∀ j < d, c i = c j → i = j) ∧
    ∀ k < d, c k ≠ c (k+1) ∧ R (r k) (c k) ∧ R (r k) (c (k+1))

-- Step 2. A shortest return on either side cannot repeat an internal vertex.
omit [DecidableEq n] in
private lemma cycle (R : n → n → Prop) (start : ∃ i j, R i j)
    (row : ∀ i j, R i j → ∃ k, k ≠ j ∧ R i k)
    (col : ∀ i j, R i j → ∃ k, k ≠ i ∧ R k j) :
    Cycle R ∨ Cycle (fun i j => R j i) := by
  classical
  obtain ⟨i,j,h⟩ := start
  let S := {p : n × n // R p.1 p.2}
  have next (p : S) : ∃ q : S, q.val.1 ≠ p.val.1 ∧ q.val.2 ≠ p.val.2 ∧ R p.val.1 q.val.2 := by
    obtain ⟨b,nb,hb⟩ := row _ _ p.property
    obtain ⟨a,na,ha⟩ := col _ _ hb
    exact ⟨⟨(a,b),ha⟩,na,nb,hb⟩
  choose f hf using next
  let w : ℕ → S := Nat.rec ⟨(i,j),h⟩ (fun _ p => f p)
  let r := fun k => (w k).val.1
  let c := fun k => (w k).val.2
  have step (k) : r (k+1) ≠ r k ∧ c (k+1) ≠ c k ∧ R (r k) (c (k+1)) := hf (w k)
  have edge (k) : R (r k) (c k) := (w k).property
  let P := fun d : ℕ => 0 < d ∧ ∃ a, c (a+d) = c a ∨ r (a+d) = r a
  have ex : ∃ d, P d := by
    have bad : ¬ Function.Injective c := by
      intro inj
      have : Finite ℕ := Finite.of_injective c inj
      exact not_finite ℕ
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨a,b,e,ne⟩ := bad
    rcases ne.lt_or_gt with l|l
    · exact ⟨b-a,by omega,a,Or.inl (by rwa [Nat.add_sub_of_le l.le, eq_comm])⟩
    · exact ⟨a-b,by omega,b,Or.inl (by rwa [Nat.add_sub_of_le l.le])⟩
  let d := Nat.find ex
  obtain ⟨hd,a,ret⟩ := show P d from Nat.find_spec ex
  have two : 2 ≤ d := by
    by_contra! lt
    rw [show d = 1 by omega] at ret
    exact ret.elim (step a).2.1 (step a).1
  have unique (b i j : ℕ) (hi : i < d) (hj : j < d)
      (e : c (b+i) = c (b+j) ∨ r (b+i) = r (b+j)) : i = j := by
    have aux (x y : ℕ) (l : x < y) (u : y < d)
        (eq : c (b+x) = c (b+y) ∨ r (b+x) = r (b+y)) : False := by
      have m : d ≤ y-x := Nat.find_min' ex ⟨by omega,b+x,by
        rw [show b+x+(y-x) = b+y by omega]
        exact eq.imp Eq.symm Eq.symm⟩
      omega
    exact le_antisymm (le_of_not_gt fun l => aux j i l hi (e.imp Eq.symm Eq.symm))
      (le_of_not_gt fun l => aux i j l hj e)
  rcases ret with ret|ret
  · exact Or.inl ⟨d,fun k => r (a+k),fun k => c (a+k),two,ret,
      fun i hi j hj e => unique a i j hi hj (.inr e),
      fun i hi j hj e => unique a i j hi hj (.inl e),
      fun k _ => ⟨(step (a+k)).2.1.symm,edge _,(step (a+k)).2.2⟩⟩
  · refine Or.inr ⟨d,fun k => c (a+1+k),fun k => r (a+k),two,ret,
      fun i hi j hj e => unique (a+1) i j hi hj (.inl e),
      fun i hi j hj e => unique a i j hi hj (.inr e), ?_⟩
    intro k _
    dsimp only
    rw [show a+1+k = a+k+1 by omega]
    exact ⟨(step (a+k)).1.symm,(step (a+k)).2.2,edge (a+k+1)⟩

private def Move (R : n → n → Prop) (E : Matrix n n ℝ) : Prop :=
  E ≠ 0 ∧ (∀ i, ∑ j, E i j = 0) ∧ (∀ j, ∑ i, E i j = 0) ∧
  ∀ i j, ¬ R i j → E i j = 0

-- Step 3. Alternating signs cancel in rows and telescope in columns.
private lemma signs {R : n → n → Prop} (h : Cycle R) : ∃ E, Move R E := by
  obtain ⟨d,r,c,two,ret,inj,_,edges⟩ := h
  let δ := fun (x y : n) => if x = y then (1:ℝ) else 0
  let E : Matrix n n ℝ := Matrix.of fun i j =>
    ∑ k ∈ Finset.range d, δ (r k) i * (δ (c k) j - δ (c (k+1)) j)
  have z : 0 < d := by omega
  refine ⟨E,?_,?_,?_,?_⟩
  · have one : E (r 0) (c 0) = 1 := by
      simp only [E,of_apply]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr z)]
      · simp [δ,(edges 0 z).1.symm]
      · intro k hk ne
        have dif : r k ≠ r 0 := fun e => ne (inj k (Finset.mem_range.mp hk) 0 z e)
        simp [δ,dif]
    intro eq
    simp [eq] at one
  · intro i
    simp only [E,of_apply]
    rw [Finset.sum_comm]
    simp [Finset.sum_sub_distrib,δ]
  · intro j
    simp only [E,of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, show ∀ a, ∑ i, δ a i = 1 by simp [δ], one_mul]
    rw [Finset.sum_range_sub' (fun k => δ (c k) j),ret,sub_self]
  · intro i j no
    simp only [E,of_apply]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases eq : r k = i
    · subst i
      obtain ⟨_,p,q⟩ := edges k (Finset.mem_range.mp hk)
      have a : c k ≠ j := by rintro rfl; contradiction
      have b : c (k+1) ≠ j := by rintro rfl; contradiction
      simp [δ,a,b]
    · simp [δ,eq]

private lemma noFraction {M : Matrix n n ℝ} (hm : M ∈ corners D) :
    ¬ ∃ i j, 0 < M i j ∧ M i j < 1 := by
  intro start
  let R := fun i j => 0 < M i j ∧ M i j < 1
  obtain ⟨nn,rows,cols⟩ := mem_doublyStochastic_iff_sum.mp hm.1
  have cyc := cycle R start (fun i j => another (nn i) (rows i) j)
    (fun i j => another (fun k => nn k j) (cols j) i)
  have move : ∃ E, Move R E := by
    rcases cyc with h|h
    · exact signs h
    obtain ⟨E,ne,a,b,s⟩ := signs h
    exact ⟨Eᵀ,fun eq => ne (by simpa using congrArg Matrix.transpose eq),b,a,fun i j => s j i⟩
  obtain ⟨E,ne,a,b,s⟩ := move
  have small : ∀ᶠ t : ℝ in 𝓝 0, M + t • E ∈ D := by
    have pos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 ≤ M i j + t * E i j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : R i j
      · have cont : Continuous (fun t : ℝ => M i j + t * E i j) := by fun_prop
        exact (cont.continuousAt.eventually (lt_mem_nhds (by simpa using h.1))).mono
          fun _ ht => le_of_lt ht
      · exact Eventually.of_forall fun t => by simpa [s i j h] using nn i j
    filter_upwards [pos] with t ht
    refine mem_doublyStochastic_iff_sum.mpr ⟨ht,fun i => ?_,fun j => ?_⟩
    · simp [Finset.sum_add_distrib,← Finset.mul_sum,rows,a]
    · simp [Finset.sum_add_distrib,← Finset.mul_sum,cols,b]
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (continuous_neg.continuousAt (x := (0:ℝ)))
  have both : ∀ᶠ t : ℝ in 𝓝 0, M + t • E ∈ D ∧ M + (-t) • E ∈ D :=
    small.and (neg.eventually small)
  obtain ⟨t,ht,plus,minus⟩ := ((eventually_mem_nhdsWithin :
      ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0).and
      (both.filter_mono nhdsWithin_le_nhds)).exists
  have eq := (hm.2 _ plus _ minus (by module)).1
  exact ne ((smul_eq_zero.mp (add_left_cancel (eq.trans (add_zero M).symm))).resolve_left
    (ne_of_gt ht))

/-- geo.convex.birkhoff.proof. Every doubly stochastic matrix is a mixture of permutations. -/
theorem birkhoff [Nonempty n] {M : Matrix n n ℝ} (hm : M ∈ doublyStochastic ℝ n) :
    M ∈ convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm n} := by
  have hull := extreme (compactD (n := n)) convex_doublyStochastic
  apply convexHull_mono _ (hull ▸ (show M ∈ D from hm) : M ∈ convexHull ℝ (corners D))
  intro A ha
  have no := noFraction ha
  obtain ⟨nn,rows,cols⟩ := mem_doublyStochastic_iff_sum.mp ha.1
  have pick (i) : ∃ j, A i j = 1 := by
    by_contra! h
    have zero (j) : A i j = 0 := by
      have lt := lt_of_le_of_ne (le_one_of_mem_doublyStochastic ha.1) (h j)
      exact le_antisymm (le_of_not_gt fun p => no ⟨i,j,p,lt⟩) (nn i j)
    simpa [zero] using rows i
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have t := pairBound (fun k => nn k (f j)) (cols (f j)) ne
    linarith [hf j,show A i (f j) = 1 by rw [← eq,hf]]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),?_⟩
  ext i j
  by_cases e : f i = j
  · subst j
    simp [PEquiv.toMatrix_apply,Option.mem_def,hf]
  · have t := pairBound (nn i) (rows i) e
    have z : A i j = 0 := by linarith [nn i j,hf i]
    simp [PEquiv.toMatrix_apply,Option.mem_def,e,z]

end Arche.Lessons.Convex.Birkhoff
