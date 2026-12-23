import Mathlib
import Arche.Lessons.RandomGraphs.Independence
import Arche.Lessons.FiniteChance.Azuma

/-! The concentration of the chromatic number (Shamir and Spencer). -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Chromatic
open Arche.Lessons.FiniteChance
open Arche.Lessons.RandomGraphs.Shared Arche.Lessons.RandomGraphs.Independence

variable {V : Type} [Fintype V]

/-! ### Step 1: the martingale -/

/-- The pairs among the vertices with the numbers `0, …, t`. -/
def early (rank : V → ℕ) (t : ℕ) : Set (Sym2 V) := {e | ∀ v ∈ e, rank v ≤ t}

/-- The part of the graph that is known at the time `t`. -/
def known (rank : V → ℕ) (t : ℕ) (G : SimpleGraph V) : SimpleGraph V := mix (early rank t) G ⊥

omit [Fintype V] in
lemma known_iff (rank : V → ℕ) (t : ℕ) (G H : SimpleGraph V) :
    known rank t G = known rank t H ↔ ∀ e ∈ early rank t, e ∈ G.edgeSet ↔ e ∈ H.edgeSet := by
  rw [known, known, ← edgeSet_inj, Set.ext_iff]
  simp only [mem_mix]
  refine forall_congr' fun e => ?_
  by_cases h : e ∈ early rank t <;> simp [h]

/-- The conditional expectations are a martingale. -/
lemma fair {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (rank : V → ℕ) (f : SimpleGraph V → ℝ) (n : ℕ) :
    Martingale.Fair (law (V := V) h0 h1) (known rank) (fun t => reveal p (early rank t) f) n := by
  intro t _ K
  -- both sides are the sum of `f` over the graphs with the known part `K`
  have key : ∀ s, t ≤ s → ∑ G ∈ Martingale.cell (known rank) t K,
      (law (V := V) h0 h1).w G * reveal p (early rank s) f G =
      mean p fun G => ind (known rank t G = K) * f G := by
    intro s hs
    rw [← mean_mul_reveal p (S := early rank s)]
    · rw [Martingale.cell, sum_filter]
      refine sum_congr rfl fun G _ => ?_
      by_cases h : known rank t G = K
      · simp only [h, ite_true, ind_true, one_mul]; rfl
      · simp only [h, ite_false, ind_false, zero_mul, mul_zero]
    · intro G H e
      dsimp only
      rw [(known_iff rank t G H).mpr fun x hx => e x fun v hv => (hx v hv).trans hs]
  rw [key t le_rfl, key (t + 1) (Nat.le_succ t)]

/-! ### Step 2: the steps are small -/

/-- The chromatic number as a natural number. -/
def chi (G : SimpleGraph V) : ℕ := G.chromaticNumber.toNat

lemma colorable_chi (G : SimpleGraph V) : G.Colorable (chi G) :=
  colorable_of_chromaticNumber_ne_top
    (chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩)

omit [Fintype V] in
lemma chi_le {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k) : chi G ≤ k :=
  ENat.toNat_le_of_le_natCast h.chromaticNumber_le

/-- The graph without the vertex `i` needs at most as many colours, and one less at the best. -/
lemma without (G : SimpleGraph V) (i : V) :
    chi (G.induce {i}ᶜ) ≤ chi G ∧ chi G ≤ chi (G.induce {i}ᶜ) + 1 := by
  constructor
  · exact chi_le ((colorable_chi G).of_hom (Embedding.induce _).toHom)
  · obtain ⟨c⟩ := colorable_chi (G.induce {i}ᶜ)
    refine chi_le ⟨Coloring.mk (fun v => if h : v = i then Fin.last _
      else (c ⟨v, h⟩).castSucc) ?_⟩
    intro u v a
    by_cases hu : u = i <;> by_cases hv : v = i
    · exact (a.ne (hu.trans hv.symm)).elim
    · simpa [hu, hv] using (Fin.castSucc_lt_last _).ne'
    · simp [hu, hv]
    · simp only [hu, hv, dite_false, ne_eq, Fin.castSucc_inj]
      exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) a

/-- `f` changes by at most one if the edges at one vertex are changed. -/
def Local (f : SimpleGraph V → ℝ) : Prop := ∀ (i : V) (G H : SimpleGraph V),
  (∀ e : Sym2 V, i ∉ e → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) → |f G - f H| ≤ 1

lemma chi_local : Local (V := V) fun G => (chi G : ℝ) := by
  intro i G H e
  have same : G.induce {i}ᶜ = H.induce {i}ᶜ := by
    ext u v
    exact e s(u.1, v.1) (by simpa [Sym2.mem_iff] using ⟨Ne.symm u.2, Ne.symm v.2⟩)
  have a := without G i
  have b := without H i
  rw [same] at a
  have : chi G ≤ chi H + 1 ∧ chi H ≤ chi G + 1 := by omega
  rw [abs_le]
  constructor
  · have : (chi H : ℝ) ≤ chi G + 1 := by exact_mod_cast this.2
    linarith
  · have : (chi G : ℝ) ≤ chi H + 1 := by exact_mod_cast this.1
    linarith

/-- Step 2: revealing the edges from one vertex to the earlier ones changes the conditional
expectation by at most one. -/
lemma smallStep {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {rank : V → ℕ} (inj : Function.Injective rank)
    {f : SimpleGraph V → ℝ} (hf : Local f) (t : ℕ) (G : SimpleGraph V) :
    |reveal p (early rank (t + 1)) f G - reveal p (early rank t) f G| ≤ 1 := by
  have bound : ∀ H, |f (mix (early rank (t + 1)) G H) - f (mix (early rank t) G H)| ≤ 1 := by
    intro H
    by_cases h : ∃ i, rank i = t + 1
    · obtain ⟨i, hi⟩ := h
      refine hf i _ _ fun e he => ?_
      have : e ∈ early rank (t + 1) ↔ e ∈ early rank t := by
        refine forall₂_congr fun v hv => ⟨fun a => ?_, fun a => a.trans (Nat.le_succ t)⟩
        have : rank v ≠ t + 1 := fun b => he (inj (b.trans hi.symm) ▸ hv)
        omega
      rw [mem_mix, mem_mix, this]
    · have : early rank (t + 1) = early rank t := by
        ext e
        refine forall₂_congr fun v hv => ⟨fun a => ?_, fun a => a.trans (Nat.le_succ t)⟩
        have : rank v ≠ t + 1 := fun b => h ⟨v, b⟩
        omega
      rw [this]; simp
  unfold reveal
  rw [← mean_sub, abs_le]
  constructor
  · rw [← mean_const (V := V) p (-1)]
    exact mean_mono h0 h1 fun H => (abs_le.mp (bound H)).1
  · rw [← mean_const (V := V) p 1]
    exact mean_mono h0 h1 fun H => (abs_le.mp (bound H)).2

/-! ### Step 3: the bound -/

/-- The one-sided bound for every function that changes little with one vertex. -/
lemma oneSide {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) {rank : V → ℕ}
    (inj : Function.Injective rank) (small : ∀ v, rank v ≤ n) {f : SimpleGraph V → ℝ}
    (hf : Local f) {r : ℝ} (hr : 0 ≤ r) :
    prob p (fun G => r * √n ≤ f G - mean p f) ≤ Real.exp (-r ^ 2 / 2) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have start : ∀ G, reveal p (early rank 0) f G = mean p f := by
    intro G
    unfold reveal
    congr 1
    funext H
    congr 1
    rw [← edgeSet_inj]
    ext e
    rw [mem_mix]
    split_ifs with h
    · have : e.IsDiag := by
        induction e with
        | _ u v => exact inj ((Nat.le_zero.mp (h u (by simp))).trans
            (Nat.le_zero.mp (h v (by simp))).symm)
      exact ⟨fun a => (G.not_isDiag_of_mem_edgeSet a this).elim,
        fun a => (H.not_isDiag_of_mem_edgeSet a this).elim⟩
    · rfl
  have finish : ∀ G, reveal p (early rank n) f G = f G := by
    intro G
    have : ∀ H, mix (early rank n) G H = G := fun H => by
      rw [← edgeSet_inj]
      ext e
      simp [mem_mix, show e ∈ early rank n from fun v _ => small v]
    simp only [reveal, this, mean_const]
  have az := Azuma.azuma (law (V := V) h0 h1) (known rank) (fun t => reveal p (early rank t) f)
    (fun _ => 1) (fair h0 h1 rank f n)
    (fun t _ G H e => by
      simp only [start]
      rw [reveal_dependsOn p _ f G H ((known_iff rank t G H).mp e)])
    (fun t _ G => smallStep h0 h1 inj hf t G) n (by simp) n0 (r * √n) (by positivity)
  simp only [start, finish] at az
  refine le_trans (le_of_eq ?_) (az.trans (le_of_eq ?_))
  · rw [Hoeffding.mass, sum_filter]
    refine sum_congr rfl fun G _ => ?_
    by_cases h : r * √n ≤ f G - mean p f
    · simp only [h, ite_true, ind_true, mul_one]; rfl
    · simp only [h, ite_false, ind_false, mul_zero]
  · congr 1
    rw [mul_pow, Real.sq_sqrt n0.le]
    field_simp

/-- prob.graphs.chromatic.proof. -/
theorem chromatic (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : ℝ) (hr : 0 ≤ r) :
    let χ : SimpleGraph (Fin n) → ℝ := fun G => (G.chromaticNumber.toNat : ℝ)
    prob p (fun G => r * √((n : ℝ) - 1) ≤ |χ G - mean p χ|) ≤ 2 * Real.exp (-r ^ 2 / 2) := by
  intro χ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have small : ∀ v : Fin (m + 1), v.val ≤ m := fun v => by omega
  have a := oneSide h0 h1 (by omega : 1 ≤ m) Fin.val_injective small chi_local hr
  have neg : Local (V := Fin (m + 1)) fun G => -1 * (chi G : ℝ) := fun i G H e => by
    have := chi_local i G H e
    rwa [← abs_neg, show -(-1 * (chi G : ℝ) - -1 * chi H) = (chi G : ℝ) - chi H by ring]
  have b := oneSide h0 h1 (by omega : 1 ≤ m) Fin.val_injective small neg hr
  rw [mean_smul] at b
  have c : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  rw [c, two_mul]
  refine le_trans ?_ (add_le_add a b)
  refine le_trans (prob_mono h0 h1 fun G hG => ?_) (prob_or_le h0 h1 _ _)
  rcases le_abs.mp hG with h | h
  · exact .inl h
  · exact .inr (h.trans (le_of_eq (by simp only [χ, chi]; ring)))

end Arche.Lessons.RandomGraphs.Chromatic
