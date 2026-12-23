import Mathlib
import Arche.Lessons.Entropy.Shared

noncomputable section
namespace Arche.Lessons.Entropy.IndependentSets
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open Arche.Lessons.FiniteChance.Shearer Arche.Lessons.Entropy.Shared
open scoped Classical

/-- The conditional entropy of a family is at most the sum of the conditional entropies. -/
lemma condSum {Ω I β : Type} [Fintype Ω] [Fintype β] {D : I → Type} [∀ i, Fintype (D i)]
    (p : Law Ω) (X : Ω → ∀ i, D i) (Y : Ω → β) (s : Finset I) :
    C p (block X s) Y ≤ ∑ i ∈ s, C p (fun w => X w i) Y := by
  have fin (t : Finset I) : Fintype (Set.range fun w => proj t (X w)) := Fintype.ofFinite _
  induction s using Finset.induction_on with
  | empty =>
    have e := same p (pair (block X ∅) Y) Y (by simp [pair, eqBlock])
    simp [C, e]
  | insert i s hi ih =>
    have a := same p (pair (block X (insert i s)) Y)
      (pair (fun w => X w i) (pair (block X s) Y)) (by simp [pair, eqBlock, and_assoc])
    have b := condMono p (fun w => X w i) Y (pair (block X s) Y) (by simp [pair])
    rw [sum_insert hi]
    unfold C at b ih ⊢
    rw [a]
    linarith

/-- The logarithm is concave: the last inequality of step 2. -/
lemma mix {q u v : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    q * (log u - log q) + (1 - q) * (log v - log (1 - q)) ≤ log (u + v) := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using log_le_log hv (by linarith)
  rcases h1.eq_or_lt with rfl | h1
  · simpa using log_le_log hu (by linarith)
  have r : 0 < 1 - q := by linarith
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (show u / q ∈ Set.Ioi (0 : ℝ) from div_pos hu h0)
    (show v / (1 - q) ∈ Set.Ioi (0 : ℝ) from div_pos hv r) h0.le r.le (by ring)
  simp only [smul_eq_mul] at c
  rwa [mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ r.ne', log_div hu.ne' h0.ne',
    log_div hv.ne' r.ne'] at c

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The independent sets of `G`. -/
abbrev Independent := {I : Finset V // G.IsIndepSet (I : Set V)}

instance : Nonempty (Independent G) := ⟨⟨∅, by simp⟩⟩

variable {G} {A B : Finset V} {d : ℕ}

/-- The values `I_v` for the vertices of one side. -/
def values (M : Finset V) (I : Independent G) : M → Bool := fun v => decide (v.val ∈ I.val)

/-- The neighbours of a vertex, as a set of vertices of the other side. -/
def near (G : SimpleGraph V) (B : Finset V) (v : V) : Finset B := univ.filter fun b => G.Adj v b

lemma nearCard (bip : G.IsBipartiteWith (A : Set V) B) (reg : G.IsRegularOfDegree d)
    {v : V} (hv : v ∈ A) : #(near G B v) = d := by
  rw [← reg v, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun b _ => b.val) ?_ ?_ ?_
  · intro b hb
    simpa [near] using hb
  · exact fun a _ b _ h => Subtype.ext h
  · intro b hb
    have hb : G.Adj v b := by simpa using hb
    exact ⟨⟨b, bip.mem_of_mem_adj hv hb⟩, by simp [near, hb], rfl⟩

/-- Step 1. Divide the entropy of the random independent set. -/
lemma divide (bip : G.IsBipartiteWith (A : Set V) B) (all : A ∪ B = univ) (hd : 1 ≤ d)
    (reg : G.IsRegularOfDegree d) :
    log (Fintype.card (Independent G)) / log 2 ≤
      ∑ v : A, (1 / d * H (uniform (Independent G)) (block (values B) (near G B v)) +
        C (uniform (Independent G)) (fun I => values A I v) (block (values B) (near G B v))) := by
  set p := uniform (Independent G)
  have fin (t : Finset B) : Fintype (Set.range fun w : Independent G =>
    proj t (values B w)) := Fintype.ofFinite _
  let order : LinearOrder B := LinearOrder.lift' (Fintype.equivFin B) (Fintype.equivFin B).injective
  have start : log (Fintype.card (Independent G)) / log 2 =
      H p (values B) + C p (values A) (values B) := by
    rw [C, add_sub_cancel, uniformH]
    intro I J h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    apply Subtype.ext
    ext v
    rcases mem_union.mp (all ▸ mem_univ v) with h | h
    · simpa [values] using congrFun a ⟨v, h⟩
    · simpa [values] using congrFun b ⟨v, h⟩
  have shearer : (d : ℝ) * H p (values B) ≤ ∑ v : A, H p (block (values B) (near G B v)) := by
    refine cover (D := fun _ => Bool) p (values B) (fun v : A => near G B v) d fun b => ?_
    rw [← nearCard bip.symm reg b.2]
    refine card_le_card fun v hv => ?_
    simpa [near, G.adj_comm] using hv
  have sides : C p (values A) (values B) ≤
      ∑ v : A, C p (fun I => values A I v) (block (values B) (near G B v)) := by
    have e := condCongr p (values A) (values B) (block (values A) univ) (values B)
      (by simp [eqBlock, funext_iff]) (fun _ _ => Iff.rfl)
    rw [e]
    refine (condSum p (values A) (values B) univ).trans (sum_le_sum fun v _ => ?_)
    refine condMono _ _ _ _ fun I J h => ?_
    rw [eqBlock, h]
    exact fun _ _ => rfl
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [start, sum_add_distrib, ← mul_sum]
  refine add_le_add ?_ sides
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ dp, mul_comm]
  exact shearer

/-- Step 2. One vertex, with the question whether all its neighbours are unoccupied. -/
lemma vertex (bip : G.IsBipartiteWith (A : Set V) B) (hd : 1 ≤ d)
    (reg : G.IsRegularOfDegree d) (v : A) :
    1 / d * H (uniform (Independent G)) (block (values B) (near G B v)) +
        C (uniform (Independent G)) (fun I => values A I v) (block (values B) (near G B v)) ≤
      1 / d * (log (2 ^ (d + 1) - 1) / log 2) := by
  set p := uniform (Independent G)
  set Y := block (D := fun _ => Bool) (values (G := G) B) (near G B v)
  have fin : Fintype (Set.range fun w : Independent G =>
    proj (D := fun _ => Bool) (near G B v) (values B w)) := Fintype.ofFinite _
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  let Z (I : Independent G) : Bool := decide (∀ b ∈ near G B v, b.val ∉ I.val)
  have ZY (I J) (h : Y I = Y J) : Z I = Z J := by
    rw [eqBlock] at h
    refine decide_eq_decide.mpr (forall₂_congr fun b hb => not_congr ?_)
    simpa [values] using h b hb
  let q := mass p Z true
  have q0 : 0 ≤ q := nn p Z true
  have total : mass p Z true + mass p Z false = 1 := by
    simpa [law] using (law p Z).total
  have q1 : q ≤ 1 := by linarith [nn p Z false]
  have mf : mass p Z false = 1 - q := by linarith
  -- the mean of a function of the answer
  have mean (a b : ℝ) : E p (fun I => if Z I then a else b) = q * a + (1 - q) * b := by
    have := group p Z fun z => if z then a else b
    rw [← this, Fintype.sum_bool, mf]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  -- if there is a neighbour in the set, `v` is not in it
  have single : C p (fun I => values A I v) Y ≤ q := by
    refine (condBound p _ Y (fun I => if Z I then 2 else 1) fun I => ?_).trans_eq ?_
    · split
      · exact ⟨univ, Fintype.card_bool.le, fun _ _ => mem_univ _⟩
      · rename_i h
        refine ⟨{false}, (card_singleton _).le, fun J e => ?_⟩
        rw [← ZY J I e] at h
        simp only [Z, decide_eq_true_eq] at h
        push Not at h
        obtain ⟨b, hb, bJ⟩ := h
        have adj : G.Adj v b := (mem_filter.mp hb).2
        refine mem_singleton.mpr (decide_eq_false fun vJ => ?_)
        exact J.2 (mem_coe.mpr vJ) (mem_coe.mpr bJ) adj.ne adj
    · trans E p fun I => if Z I then 1 else 0
      · congr 1
        funext I
        split <;> simp [two.ne']
      · rw [mean]; ring
  -- first the answer, then the values
  have first : H p Y = H p Z + C p Y Z := by
    rw [C, add_sub_cancel]
    exact same p Y (pair Y Z) (by simp only [pair, Prod.mk.injEq]; grind)
  have second : C p Y Z ≤ (1 - q) * (log (2 ^ d - 1) / log 2) := by
    refine (condBound p Y Z (fun I => if Z I then 1 else 2 ^ d - 1) fun I => ?_).trans_eq ?_
    · split
      · rename_i h
        refine ⟨{Y I}, (card_singleton _).le, fun J e => mem_singleton.mpr ?_⟩
        rw [h] at e
        have e := of_decide_eq_true e
        have h := of_decide_eq_true h
        rw [eqBlock]
        intro b hb
        simp [values, e b hb, h b hb]
      · rename_i h
        have c : #((univ : Finset (near G B v → Bool)).erase fun _ => false) = 2 ^ d - 1 := by
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_coe, nearCard bip reg v.2]
        refine ⟨univ.filter fun x => x.val ≠ fun _ => false, ?_, fun J e => ?_⟩
        · rw [← c]
          exact card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.mpr
            (mem_erase.mpr ⟨(mem_filter.mp hx).2, mem_univ _⟩)) Subtype.val_injective.injOn
        · refine mem_filter.mpr ⟨mem_univ _, fun z => h ?_⟩
          rw [← e]
          refine decide_eq_true fun b hb => ?_
          exact of_decide_eq_false (congrFun z ⟨b, hb⟩)
    · trans E p fun I => if Z I then 0 else log (2 ^ d - 1) / log 2
      · congr 1
        funext I
        split
        · simp
        · rw [Nat.cast_sub Nat.one_le_two_pow]
          push_cast
          rfl
      · rw [mean]; ring
  have answer : H p Z = q * info q + (1 - q) * info (1 - q) := by
    have := group p Z fun z => info (mass p Z z)
    rw [H, ← this, Fintype.sum_bool, mf]
    ring
  have big : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have m := div_le_div_of_nonneg_right
    (mix q0 q1 (show (0 : ℝ) < 2 ^ d by positivity) (show (0 : ℝ) < 2 ^ d - 1 by linarith)) two.le
  rw [show (2 : ℝ) ^ d + (2 ^ d - 1) = 2 ^ (d + 1) - 1 by ring, log_pow] at m
  have e : (q * (d * log 2 - log q) + (1 - q) * (log (2 ^ d - 1) - log (1 - q))) / log 2 =
      d * q + (q * info q + (1 - q) * info (1 - q) + (1 - q) * (log (2 ^ d - 1) / log 2)) := by
    unfold info
    field_simp [two.ne']
    ring
  rw [e] at m
  have t := mul_le_mul_of_nonneg_left single dp.le
  have f : (1 : ℝ) / d * H p Y + C p (fun I => values A I v) Y =
      1 / d * (H p Y + d * C p (fun I => values A I v) Y) := by field_simp
  rw [f]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- The bound: add the two steps over the vertices of one side. -/
theorem bound (bip : G.IsBipartiteWith (A : Set V) B) (all : A ∪ B = univ) (hd : 1 ≤ d)
    (reg : G.IsRegularOfDegree d) :
    (#(univ.filter fun I : Finset V => G.IsIndepSet (I : Set V)) : ℝ) ≤
      (2 ^ (d + 1) - 1 : ℝ) ^ ((#A : ℝ) / d) := by
  have s := (divide bip all hd reg).trans (sum_le_sum fun v _ => vertex bip hd reg v)
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right two, mul_one_div] at s
  have b : (0 : ℝ) < 2 ^ (d + 1) - 1 := by
    linarith [one_lt_pow₀ (one_lt_two : (1 : ℝ) < 2) (show d + 1 ≠ 0 by omega)]
  rw [← log_rpow b, log_le_log_iff (by exact_mod_cast Fintype.card_pos) (rpow_pos_of_pos b _),
    Fintype.card_subtype] at s
  exact s
end

/-- `m` disjoint copies of the complete bipartite graph with `d` vertices on each side. -/
def copies (m d : ℕ) : SimpleGraph (Fin m × (Fin d ⊕ Fin d)) where
  Adj x y := x.1 = y.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def left (m d : ℕ) : Finset (Fin m × (Fin d ⊕ Fin d)) := univ.filter fun x => x.2.isLeft
def right (m d : ℕ) : Finset (Fin m × (Fin d ⊕ Fin d)) := univ.filter fun x => x.2.isRight

/-- One copy: one of the two parts of an independent set is empty. -/
lemma single (d : ℕ) : #(univ.filter fun I : Finset (Fin d ⊕ Fin d) =>
    (completeBipartiteGraph (Fin d) (Fin d)).IsIndepSet (I : Set (Fin d ⊕ Fin d))) =
      2 ^ d + 2 ^ d - 1 := by
  have e : #(univ.filter fun I : Finset (Fin d ⊕ Fin d) =>
      (completeBipartiteGraph (Fin d) (Fin d)).IsIndepSet (I : Set (Fin d ⊕ Fin d))) =
      #((({∅} : Finset (Finset (Fin d))) ×ˢ (univ : Finset (Finset (Fin d)))) ∪
        (univ ×ˢ {∅})) := by
    refine card_equiv Finset.sumEquiv.toEquiv fun I => ?_
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product, mem_singleton, and_true]
    constructor
    · intro h
      by_contra! n
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := n
      have ha : Sum.inl a ∈ I := by simpa using ha
      have hb : Sum.inr b ∈ I := by simpa using hb
      exact h (mem_coe.mpr ha) (mem_coe.mpr hb) (by simp) (by simp)
    · rintro h (a | a) ha (b | b) hb _ adj
      · simp at adj
      · rcases h with h | h
        · exact absurd (show a ∈ (∅ : Finset _) from h ▸ (by simpa using ha)) (notMem_empty _)
        · exact absurd (show b ∈ (∅ : Finset _) from h ▸ (by simpa using hb)) (notMem_empty _)
      · rcases h with h | h
        · exact absurd (show b ∈ (∅ : Finset _) from h ▸ (by simpa using hb)) (notMem_empty _)
        · exact absurd (show a ∈ (∅ : Finset _) from h ▸ (by simpa using ha)) (notMem_empty _)
      · simp at adj
  have i := card_union_add_card_inter (({∅} : Finset (Finset (Fin d))) ×ˢ
    (univ : Finset (Finset (Fin d)))) (univ ×ˢ {∅})
  rw [product_inter_product] at i
  simp only [inter_univ, univ_inter, card_product, card_singleton, card_univ, Fintype.card_finset,
    Fintype.card_fin, one_mul, mul_one] at i
  omega

/-- The copies are independent of each other. -/
lemma count (m d : ℕ) : #(univ.filter fun I : Finset (Fin m × (Fin d ⊕ Fin d)) =>
    (copies m d).IsIndepSet (I : Set _)) = (2 ^ (d + 1) - 1) ^ m := by
  have e : 2 ^ (d + 1) - 1 = 2 ^ d + 2 ^ d - 1 := by rw [pow_succ]; omega
  rw [e, ← single]
  trans #(Fintype.piFinset fun _ : Fin m => univ.filter fun I : Finset (Fin d ⊕ Fin d) =>
    (completeBipartiteGraph (Fin d) (Fin d)).IsIndepSet (I : Set (Fin d ⊕ Fin d)))
  · refine card_nbij' (fun I i => univ.filter fun x => (i, x) ∈ I)
      (fun f => univ.filter fun x => x.2 ∈ f x.1) ?_ ?_ ?_ ?_
    · intro I hI
      refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, ?_⟩)
      intro x hx y hy n adj
      have hx : (i, x) ∈ I := by simpa using hx
      have hy : (i, y) ∈ I := by simpa using hy
      exact (mem_filter.mp hI).2 (mem_coe.mpr hx) (mem_coe.mpr hy) (by simpa using n) ⟨rfl, adj⟩
    · intro f hf
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rintro ⟨i, x⟩ hx ⟨j, y⟩ hy _ ⟨h, adj⟩
      obtain rfl : i = j := h
      have hx : x ∈ f i := by simpa using hx
      have hy : y ∈ f i := by simpa using hy
      exact (mem_filter.mp (Fintype.mem_piFinset.mp (mem_coe.mp hf) i)).2
        (mem_coe.mpr hx) (mem_coe.mpr hy) adj.ne adj
    · intro I _
      ext x
      simp
    · intro f _
      ext i x
      simp
  · simp

lemma leftCard (m d : ℕ) : #(left m d) = m * d := by
  have : left m d = univ ×ˢ (univ.filter fun x : Fin d ⊕ Fin d => x.isLeft) := by
    ext x; simp [left]
  rw [this, card_product, card_univ, Fintype.card_fin]
  congr 1
  rw [card_filter, Fintype.sum_sum_type]
  simp

lemma copiesBipartite (m d : ℕ) :
    (copies m d).IsBipartiteWith (left m d : Set _) (right m d) ∧
    left m d ∪ right m d = univ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [disjoint_coe, disjoint_left]
    rintro ⟨i, x | x⟩ <;> simp [left, right]
  · rintro ⟨i, x | x⟩ ⟨j, y | y⟩ <;> simp [left, right, copies]
  · ext ⟨i, x | x⟩ <;> simp [left, right]

lemma copiesRegular (m d : ℕ) : (copies m d).IsRegularOfDegree d := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  trans #(univ : Finset (Fin d))
  · symm
    obtain ⟨i, x | x⟩ := v
    · refine card_bij (fun y _ => (i, .inr y)) ?_ (by simp) ?_
      · intro y _
        rw [SimpleGraph.mem_neighborFinset]
        simp [copies]
      · rintro ⟨j, y | y⟩ h <;> rw [SimpleGraph.mem_neighborFinset] at h <;>
          simp [copies] at h ⊢
        exact h
    · refine card_bij (fun y _ => (i, .inl y)) ?_ (by simp) ?_
      · intro y _
        rw [SimpleGraph.mem_neighborFinset]
        simp [copies]
      · rintro ⟨j, y | y⟩ h <;> rw [SimpleGraph.mem_neighborFinset] at h <;>
          simp [copies] at h ⊢
        exact h
  · simp

/-- Equality for the disjoint copies, which satisfy the hypotheses of the bound. -/
theorem equality (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (copies m d).IsBipartiteWith (left m d : Set _) (right m d) ∧
    left m d ∪ right m d = univ ∧ (copies m d).IsRegularOfDegree d ∧ #(left m d) = m * d ∧
    (#(univ.filter fun I : Finset (Fin m × (Fin d ⊕ Fin d)) =>
      (copies m d).IsIndepSet (I : Set _)) : ℝ) =
      (2 ^ (d + 1) - 1 : ℝ) ^ ((#(left m d) : ℝ) / d) := by
  refine ⟨(copiesBipartite m d).1, (copiesBipartite m d).2, copiesRegular m d, leftCard m d, ?_⟩
  have dp : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [count, leftCard, Nat.cast_mul, mul_div_cancel_right₀ _ dp, rpow_natCast, Nat.cast_pow,
    Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

/-- prob.entropy.independent-sets.proof: the bound for every bipartite graph in which each vertex
has `d` neighbours, and equality for the disjoint copies of the complete one. -/
theorem result {d : ℕ} (hd : 1 ≤ d) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Finset V),
      G.IsBipartiteWith (A : Set V) B → A ∪ B = univ → G.IsRegularOfDegree d →
      (#(univ.filter fun I : Finset V => G.IsIndepSet (I : Set V)) : ℝ) ≤
        (2 ^ (d + 1) - 1 : ℝ) ^ ((#A : ℝ) / d)) ∧
    ∀ m : ℕ, (copies m d).IsBipartiteWith (left m d : Set _) (right m d) ∧
      left m d ∪ right m d = univ ∧ (copies m d).IsRegularOfDegree d ∧ #(left m d) = m * d ∧
      (#(univ.filter fun I : Finset (Fin m × (Fin d ⊕ Fin d)) =>
        (copies m d).IsIndepSet (I : Set _)) : ℝ) =
        (2 ^ (d + 1) - 1 : ℝ) ^ ((#(left m d) : ℝ) / d) :=
  ⟨fun _ _ _ _ _ bip all reg => bound bip all hd reg, fun m => equality m hd⟩
end Arche.Lessons.Entropy.IndependentSets
