import Mathlib

namespace Arche.Lessons.InfiniteSets.AlmostDisjoint

open Set Function Filter
open scoped Topology Classical

def family := ∃ A : ℝ → Set ℕ, Injective A ∧ (∀ x, (A x).Infinite) ∧
  ∀ x y, x ≠ y → (A x ∩ A y).Finite

private lemma carry {W : Type} [Countable W] [Infinite W] (A : ℝ → Set W)
    (inf : ∀ x, (A x).Infinite) (fin : ∀ x y, x ≠ y → (A x ∩ A y).Finite) : family := by
  obtain ⟨e⟩ : Nonempty (W ≃ ℕ) := nonempty_equiv_of_countable
  have i (x) := (inf x).image e.injective.injOn
  have f (x y) (h : x ≠ y) : (e '' A x ∩ e '' A y).Finite := by
    rw [← image_inter e.injective]; exact (fin x y h).image _
  refine ⟨_,?_,i,f⟩
  intro x y he
  by_contra h
  exact i x (by simpa only [← show e '' A x = e '' A y from he,inter_self] using f x y h)

private lemma approx (x : ℝ) : ∃ q : ℕ → ℚ, Injective q ∧
    (∀ n, dist (q n : ℝ) x < 1 / ((n : ℝ)+1)) ∧
    Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨u,hu,_,ht⟩ := Real.exists_seq_rat_strictMono_tendsto x
  choose N hN using fun n : ℕ => Metric.tendsto_atTop.mp ht (1 / ((n : ℝ)+1)) (by positivity)
  let k : ℕ → ℕ := Nat.rec (N 0) (fun n j => max (j+1) (N (n+1)))
  have inc : StrictMono k := strictMono_nat_of_lt_succ fun i => Nat.lt_succ_self _ |>.trans_le (le_max_left (k i+1) (N (i+1)))
  have bound (n) : N n ≤ k n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  exact ⟨u ∘ k,hu.injective.comp inc.injective,fun n => hN n _ (bound n),
    ht.comp inc.tendsto_atTop⟩

private lemma common {u v : ℕ → ℚ} {x : ℝ} (hv : Injective v)
    (h : ∀ n, v n ∈ range u) (t : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (v n : ℝ)) atTop (𝓝 x) := by
  choose k hk using h
  have hi : Injective k := fun i j e => hv ((hk i).symm.trans ((congrArg u e).trans (hk j)))
  have tk := hi.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at tk
  simpa [comp_def,hk] using t.comp tk

/-- set.size.almost-disjoint.proof-by-approximation — distinct approximants and unique limits. -/
theorem approximation : family := by
  choose q iq _ tq using approx
  apply carry (fun x => range (q x)) (fun x => infinite_range_of_injective (iq x))
  intro x y ne
  by_contra inf
  let e := Set.Infinite.natEmbedding _ inf
  let v (n) := (e n).val
  have iv : Injective v := Subtype.val_injective.comp e.injective
  exact ne (tendsto_nhds_unique (common iv (fun n => (e n).property.1) (tq x))
    (common iv (fun n => (e n).property.2) (tq y)))

abbrev Word := Σ n : ℕ, Fin n → Bool

noncomputable def initial (s : Set ℕ) (n : ℕ) : Word :=
  ⟨n,fun i => decide (i.val ∈ s)⟩

private lemma lengthInj (s) : Injective (initial s) :=
  fun _ _ h => congrArg Sigma.fst h

private lemma overlap (s t : Set ℕ) (n : ℕ) (first : ∀ i < n, i ∈ s ↔ i ∈ t)
    (d : ¬ (n ∈ s ↔ n ∈ t)) :
    range (initial s) ∩ range (initial t) = initial s '' Iic n := by
  ext w
  constructor
  · rintro ⟨⟨k,rfl⟩,⟨j,e⟩⟩
    have : j = k := congrArg Sigma.fst e
    subst j
    refine ⟨k,show k ≤ n from le_of_not_gt fun h => ?_,rfl⟩
    have eq := eq_of_heq (Sigma.mk.inj e).2
    exact d (by simpa [iff_comm] using congrFun eq ⟨n,h⟩)
  · rintro ⟨k,h,rfl⟩
    refine ⟨⟨k,rfl⟩,⟨k,?_⟩⟩
    unfold initial
    congr 1
    funext i
    simp [first i (lt_of_lt_of_le i.isLt h)]

private lemma cuts : ∃ c : ℝ → Set ℕ, StrictMono c := by
  obtain ⟨q⟩ : Nonempty (ℕ ≃ ℚ) := nonempty_equiv_of_countable
  refine ⟨fun x => {i | (q i : ℝ) < x},?_⟩
  intro x y l
  obtain ⟨r,h,k⟩ := exists_rat_btwn l
  refine ⟨fun i hi => lt_trans (show (q i : ℝ) < x from hi) l,fun back => ?_⟩
  have t : (q (q.symm r) : ℝ) < x := back (show (q (q.symm r) : ℝ) < y by simpa)
  exact h.not_ge (by simpa using t.le)

/-- set.size.almost-disjoint.proof-by-branches — index from zero, including the empty word. -/
theorem branches : family ∧ ∀ s t n, (∀ i < n, i ∈ s ↔ i ∈ t) → ¬ (n ∈ s ↔ n ∈ t) →
    (range (initial s) ∩ range (initial t)).ncard = n+1 := by
  constructor
  · obtain ⟨c,hc⟩ := cuts
    let bits (s : Set ℕ) (i : ℕ) := decide (i ∈ s)
    have ib : Injective bits := by
      intro s t e; ext i; simpa [bits] using congrFun e i
    have rev := (Cardinal.cantorFunction_injective (c := 1/10) (by norm_num)
      (by norm_num)).comp ib
    obtain ⟨index⟩ := Embedding.antisymm ⟨c,hc.injective⟩ ⟨_,rev⟩
    have : Infinite Word := Infinite.of_injective _ (lengthInj ∅)
    apply carry (fun x => range (initial (index x))) (fun _ => infinite_range_of_injective (lengthInj _))
    intro x y ne
    have ex : ∃ i, ¬ (i ∈ index x ↔ i ∈ index y) := by
      by_contra! h; exact ne (index.injective (Set.ext h))
    rw [overlap _ _ (Nat.find ex) (fun _ h => not_not.mp (Nat.find_min ex h)) (Nat.find_spec ex)]
    exact (finite_Iic _).image _
  · intro s t n h d
    rw [overlap s t n h d,ncard_image_of_injective _ (lengthInj s),ncard_Iic]
    simp

def nextProperty (C : Set (Set ℕ)) := ∀ a ∈ C, (∃ b ∈ C, a < b) →
  ∃ b ∈ C, a < b ∧ ∀ d ∈ C, a < d → b ≤ d

private lemma successors (C : Set (Set ℕ)) (lin : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a)
    (h : nextProperty C) : C.Countable := by
  have label (a : C) : ∃ i : Option ℕ, (i = none ↔ ¬ ∃ b ∈ C, a.val < b) ∧
      ∀ n, i = some n → n ∉ a.val ∧ ∀ d ∈ C, a.val < d → n ∈ d := by
    by_cases e : ∃ b ∈ C, a.val < b
    · obtain ⟨b,_,l,m⟩ := h _ a.property e
      obtain ⟨n,hb,ha⟩ := Set.exists_of_ssubset l
      exact ⟨some n,by simp [e],by intro k hk; cases hk; exact ⟨ha,fun d hd ld => m d hd ld hb⟩⟩
    · exact ⟨none,by simp [e],by simp⟩
  choose f hf using label
  have sep (a b : C) (l : a.val < b.val) : f a ≠ f b := by
    intro e
    cases t : f a with
    | none => exact (hf a).1.mp t ⟨_,b.property,l⟩
    | some n => exact ((hf b).2 n (e.symm.trans t)).1 (((hf a).2 n t).2 _ b.property l)
  apply Set.countable_coe_iff.mp
  apply Injective.countable (f := f)
  intro a b e
  apply Subtype.ext
  rcases lin _ a.property _ b.property with l|l
  · exact l.eq_or_lt.resolve_right fun h => sep _ _ h e
  · exact (l.eq_or_lt.resolve_right fun h => sep _ _ h e.symm).symm

/-- set.size.false-chain.witness — rational cuts and the immediate-successor correction. -/
theorem chain : (∃ c : ℝ → Set ℕ, StrictMono c ∧ ¬ (range c).Countable ∧
    ∀ x y, x < y → ¬ (c '' Ioo x y).Countable) ∧
    ∀ C : Set (Set ℕ), (∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) → nextProperty C → C.Countable := by
  obtain ⟨c,h⟩ := cuts
  refine ⟨⟨c,h,?_,?_⟩,successors⟩
  · intro k
    exact not_countable_univ (α := ℝ) ((k.preimage h.injective).mono fun x _ => show c x ∈ range c from ⟨x,rfl⟩)
  · intro x y l k
    exact l.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((k.preimage h.injective).mono
      fun i hi => mem_image_of_mem c hi))

end Arche.Lessons.InfiniteSets.AlmostDisjoint
