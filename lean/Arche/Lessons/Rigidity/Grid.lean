import Arche.Lessons.Rigidity.Shared
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin

open Matrix
open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Grid
open Shared

variable {m n : ℕ}

/-- The joints `(i,j)` with `0 ≤ i ≤ m` and `0 ≤ j ≤ n`. -/
abbrev Joint (m n : ℕ) := Fin (m + 1) × Fin (n + 1)

/-- The place of a joint in the plane. -/
def pos (P : Joint m n) : Fin 2 → ℝ := ![(P.1 : ℕ), (P.2 : ℕ)]

/-- A bracing: for the square in the column `i` and the row `j` no diagonal (`none`), the diagonal
from the lower left to the upper right corner (`some true`), or the other one (`some false`). -/
abbrev Bracing (m n : ℕ) := Fin m → Fin n → Option Bool

/-- The two ends of a diagonal of a square. -/
def diagonal (i : Fin m) (j : Fin n) : Bool → Sym2 (Joint m n)
  | true => s((i.castSucc, j.castSucc), (i.succ, j.succ))
  | false => s((i.castSucc, j.succ), (i.succ, j.castSucc))

/-- The rods: all pairs at the distance `1`, and the chosen diagonals. -/
def grid (B : Bracing m n) : SimpleGraph (Joint m n) :=
  SimpleGraph.fromRel fun P Q => (pos P - pos Q) ⬝ᵥ (pos P - pos Q) = 1 ∨
    ∃ i j t, B i j = some t ∧ s(P, Q) = diagonal i j t

/-- The graph `H` of the columns and rows. -/
def braces (B : Bracing m n) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj
    | .inl i, .inr j => (B i j).isSome
    | .inr j, .inl i => (B i j).isSome
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

/-- The number of the diagonal rods, one in each braced square. -/
def rods (B : Bracing m n) : ℕ :=
  (Finset.univ.filter fun q : Fin m × Fin n => (B q.1 q.2).isSome).card

lemma adj_iff (B : Bracing m n) (P Q : Joint m n) : (grid B).Adj P Q ↔
    (pos P - pos Q) ⬝ᵥ (pos P - pos Q) = 1 ∨
      ∃ i j t, B i j = some t ∧ s(P, Q) = diagonal i j t := by
  have hs : (pos Q - pos P) ⬝ᵥ (pos Q - pos P) = (pos P - pos Q) ⬝ᵥ (pos P - pos Q) := by
    rw [← neg_sub, neg_dotProduct_neg]
  rw [grid, SimpleGraph.fromRel_adj, hs, Sym2.eq_swap (a := Q), or_self]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | ⟨i, j, t, -, h⟩
  · simp at h
  · cases t <;> simp [diagonal, Prod.ext_iff, Fin.ext_iff] at h <;> omega

/-- Two joints at the distance `1` have the same first or the same second coordinate. -/
lemma dist_one {P Q : Joint m n} (h : (pos P - pos Q) ⬝ᵥ (pos P - pos Q) = 1) :
    P.1 = Q.1 ∨ P.2 = Q.2 := by
  simp only [pos, dotProduct, Fin.sum_univ_two, Pi.sub_apply, cons_val_zero, cons_val_one] at h
  have h' : ((P.1 : ℕ) - (Q.1 : ℕ) : ℤ) * ((P.1 : ℕ) - (Q.1 : ℕ)) +
      ((P.2 : ℕ) - (Q.2 : ℕ)) * ((P.2 : ℕ) - (Q.2 : ℕ)) = 1 := by exact_mod_cast h
  by_contra hn
  push Not at hn
  have h1 : ((P.1 : ℕ) - (Q.1 : ℕ) : ℤ) ≠ 0 := fun h => hn.1 (Fin.ext (by omega))
  have h2 : ((P.2 : ℕ) - (Q.2 : ℕ) : ℤ) ≠ 0 := fun h => hn.2 (Fin.ext (by omega))
  have := mul_self_pos.2 h1
  have := mul_self_pos.2 h2
  omega

/-- The motion with horizontal velocities `f(j)` and vertical velocities `g(i)`. -/
def flow (f : Fin (n + 1) → ℝ) (g : Fin (m + 1) → ℝ) (P : Joint m n) : Fin 2 → ℝ :=
  ![f P.2, g P.1]

/-- `φ_j = f(j-1) - f(j)`. -/
def phi (f : Fin (n + 1) → ℝ) (j : Fin n) : ℝ := f j.castSucc - f j.succ
/-- `γ_i = g(i) - g(i-1)`. -/
def gam (g : Fin (m + 1) → ℝ) (i : Fin m) : ℝ := g i.succ - g i.castSucc

/-- Each diagonal, of either direction, says `φ_j = γ_i`. -/
lemma diagonal_iff (f : Fin (n + 1) → ℝ) (g : Fin (m + 1) → ℝ) (i : Fin m) (j : Fin n) (t : Bool)
    {P Q : Joint m n} (h : s(P, Q) = diagonal i j t) :
    (pos P - pos Q) ⬝ᵥ (flow f g P - flow f g Q) = 0 ↔ phi f j = gam g i := by
  cases t <;> rw [diagonal, Sym2.eq_iff] at h <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [pos, flow, dotProduct, Fin.sum_univ_two, phi, gam] <;>
    constructor <;> intro h <;> linarith

/-- The functions `f`, `g` give a motion if and only if `φ_j = γ_i` for each braced square. -/
lemma flow_mem (B : Bracing m n) (f : Fin (n + 1) → ℝ) (g : Fin (m + 1) → ℝ) :
    flow f g ∈ motions (grid B) pos ↔ ∀ i j, (B i j).isSome → phi f j = gam g i := by
  constructor
  · intro h i j hB
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨P, Q, hPQ⟩ : ∃ P Q, s(P, Q) = diagonal i j t := by
      cases t <;> exact ⟨_, _, rfl⟩
    exact (diagonal_iff f g i j t hPQ).1 (h P Q ((adj_iff B P Q).2 (.inr ⟨i, j, t, ht, hPQ⟩)))
  · intro h P Q hPQ
    rcases (adj_iff B P Q).1 hPQ with h1 | ⟨i, j, t, ht, h2⟩
    · rcases dist_one h1 with e | e <;>
        simp [pos, flow, dotProduct, Fin.sum_univ_two, e]
    · exact (diagonal_iff f g i j t h2).2 (h i j (by simp [ht]))

/-- Every motion has this form: each horizontal rod keeps the first component of the velocity,
and each vertical rod the second. -/
lemma eq_flow (B : Bracing m n) {u : Joint m n → Fin 2 → ℝ} (h : u ∈ motions (grid B) pos) :
    ∃ f g, u = flow f g := by
  have hor : ∀ (i : Fin m) (j : Fin (n + 1)), u (i.succ, j) 0 = u (i.castSucc, j) 0 := by
    intro i j
    have := h (i.succ, j) (i.castSucc, j) ((adj_iff B _ _).2
      (.inl (by simp [pos, dotProduct, Fin.sum_univ_two])))
    simp [pos, dotProduct, Fin.sum_univ_two] at this
    linarith
  have ver : ∀ (i : Fin (m + 1)) (j : Fin n), u (i, j.succ) 1 = u (i, j.castSucc) 1 := by
    intro i j
    have := h (i, j.succ) (i, j.castSucc) ((adj_iff B _ _).2
      (.inl (by simp [pos, dotProduct, Fin.sum_univ_two])))
    simp [pos, dotProduct, Fin.sum_univ_two] at this
    linarith
  refine ⟨fun j => u (0, j) 0, fun i => u (i, 0) 1, ?_⟩
  funext ⟨i, j⟩ k
  fin_cases k
  · change u (i, j) 0 = u (0, j) 0
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [hor, ih]
  · change u (i, j) 1 = u (i, 0) 1
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [ver, ih]

/-- The motion is trivial if and only if all `φ_j` and `γ_i` are equal to one number. -/
lemma trivial_iff (f : Fin (n + 1) → ℝ) (g : Fin (m + 1) → ℝ) :
    IsTrivial pos (flow f g : Joint m n → Fin 2 → ℝ) ↔
      ∃ c, (∀ j, phi f j = c) ∧ ∀ i, gam g i = c := by
  constructor
  · rintro ⟨A, hA, b, h⟩
    have a00 : A 0 0 = 0 := by
      have := congrFun (congrFun hA 0) 0; simp at this; linarith
    have a11 : A 1 1 = 0 := by
      have := congrFun (congrFun hA 1) 1; simp at this; linarith
    have a01 : A 0 1 = - A 1 0 := by
      have := congrFun (congrFun hA 1) 0; simpa using this
    -- `f(j) = -cj + b₁` and `g(i) = ci + b₂`
    have hf : ∀ j : Fin (n + 1), f j = - A 1 0 * (j : ℕ) + b 0 := by
      intro j
      have := congrFun (h (0, j)) 0
      simpa [flow, pos, mulVec, dotProduct, Fin.sum_univ_two, a00, a01] using this
    have hg : ∀ i : Fin (m + 1), g i = A 1 0 * (i : ℕ) + b 1 := by
      intro i
      have := congrFun (h (i, 0)) 1
      simpa [flow, pos, mulVec, dotProduct, Fin.sum_univ_two, a11] using this
    refine ⟨A 1 0, fun j => ?_, fun i => ?_⟩
    · rw [phi, hf, hf]; simp; ring
    · rw [gam, hg, hg]; simp; ring
  · rintro ⟨c, hf, hg⟩
    have ef : ∀ j : Fin (n + 1), f j = f 0 - c * (j : ℕ) := by
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        have := hf j
        rw [phi, ih] at this
        simp at this ⊢; linarith
    have eg : ∀ i : Fin (m + 1), g i = g 0 + c * (i : ℕ) := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have := hg i
        rw [gam, ih] at this
        simp at this ⊢; linarith
    refine ⟨!![0, -c; c, 0], ?_, ![f 0, g 0], fun P => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · funext k
      fin_cases k
      · simp [flow, pos]; rw [ef P.2]; ring
      · simp [flow, pos]; rw [eg P.1]; ring

/-- Functions with given differences: start with `0` and add up. -/
lemma add_up {k : ℕ} (h : Fin k → ℝ) : ∃ f : Fin (k + 1) → ℝ, ∀ j, f j.succ - f j.castSucc = h j :=
  ⟨Fin.partialSum h, fun j => by rw [Fin.partialSum_succ]; ring⟩

/-- If `H` is connected, the framework is rigid. -/
lemma rigid_of_connected (B : Bracing m n) (hH : (braces B).Connected) :
    InfRigid (grid B) pos := by
  intro u hu
  obtain ⟨f, g, rfl⟩ := eq_flow B hu
  have hB := (flow_mem B f g).1 hu
  let ψ : Fin m ⊕ Fin n → ℝ := Sum.elim (gam g) (phi f)
  have hadj : ∀ v w, (braces B).Adj v w → ψ v = ψ w := by
    rintro (i | j) (i' | j') h
    · exact h.elim
    · exact (hB i j' h).symm
    · exact hB i' j h
    · exact h.elim
  have hall : ∀ v w, ψ v = ψ w := by
    intro v w
    obtain ⟨p⟩ := hH.preconnected v w
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨v₀⟩ := hH.nonempty
  exact (trivial_iff f g).2 ⟨ψ v₀, fun j => hall (.inr j) v₀, fun i => hall (.inl i) v₀⟩

/-- If `H` is not connected, one component turns and the others do not. -/
lemma connected_of_rigid (hm : 1 ≤ m) (B : Bracing m n) (hr : InfRigid (grid B) pos) :
    (braces B).Connected := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl ⟨0, hm⟩⟩
  by_contra hn
  have hn' : ¬ (braces B).Preconnected := fun h => hn ⟨h⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hn'
  obtain ⟨v, w, hvw⟩ := hn'
  let ψ : Fin m ⊕ Fin n → ℝ := fun z => if (braces B).Reachable v z then 1 else 0
  have hadj : ∀ y z, (braces B).Adj y z → ψ y = ψ z := by
    intro y z h
    have : (braces B).Reachable v y ↔ (braces B).Reachable v z :=
      ⟨fun k => k.trans h.reachable, fun k => k.trans h.symm.reachable⟩
    simp [ψ, this]
  obtain ⟨f, hf⟩ := add_up fun j => - ψ (.inr j)
  obtain ⟨g, hg⟩ := add_up fun i => ψ (.inl i)
  have hf' : ∀ j, phi f j = ψ (.inr j) := fun j => by rw [phi, ← neg_sub, hf, neg_neg]
  have hg' : ∀ i, gam g i = ψ (.inl i) := hg
  have hu : flow f g ∈ motions (grid B) pos := (flow_mem B f g).2 fun i j h => by
    rw [hf', hg']
    exact hadj (.inr j) (.inl i) h
  obtain ⟨c, h1, h2⟩ := (trivial_iff f g).1 (hr _ hu)
  have hc : ∀ z, ψ z = c := by
    rintro (i | j)
    · rw [← hg', h2]
    · rw [← hf', h1]
  have := (hc v).trans (hc w).symm
  simp [ψ, hvw] at this

/-- `H` has one edge for each braced square. -/
lemma edges_braces (B : Bracing m n) : (braces B).edgeSet.ncard = rods B := by
  rw [rods, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun q _ => s(.inl q.1, .inr q.2)) ?_ ?_ ?_
  · intro q hq
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
  · rintro ⟨i, j⟩ ⟨i', j'⟩ _ _ h
    simpa [Sym2.eq_iff] using h
  · intro e he
    induction e using Sym2.ind with
    | _ v w =>
      rcases v with i | j <;> rcases w with i' | j'
      · exact he.elim
      · exact ⟨(i, j'), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩), rfl⟩
      · exact ⟨(i', j), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩), Sym2.eq_swap⟩
      · exact he.elim

/-- A connected graph with `m+n` vertices has at least `m+n-1` edges. -/
lemma lower (B : Bracing m n) (h : (braces B).Connected) : m + n - 1 ≤ rods B := by
  have := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Nat.card_coe_set_eq, edges_braces] at this
  omega

/-- All squares of the first column and of the first row are braced. -/
def corner (m n : ℕ) : Bracing m n := fun i j =>
  if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then some true else none

lemma corner_connected (hm : 1 ≤ m) (hn : 1 ≤ n) : (braces (corner m n)).Connected := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have row : ∀ j, (braces (corner m n)).Adj (.inl i₀) (.inr j) := fun j => by
    change (corner m n i₀ j).isSome; simp [corner, i₀]
  have col : ∀ i, (braces (corner m n)).Adj (.inr j₀) (.inl i) := fun i => by
    change (corner m n i j₀).isSome; simp [corner, j₀]
  have all : ∀ v, (braces (corner m n)).Reachable (.inl i₀) v := by
    rintro (i | j)
    · exact (row j₀).reachable.trans (col i).reachable
    · exact (row j).reachable
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl i₀⟩
  exact ⟨fun v w => (all v).symm.trans (all w)⟩

lemma corner_rods (hm : 1 ≤ m) (hn : 1 ≤ n) : rods (corner m n) = m + n - 1 := by
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have e : (Finset.univ.filter fun q : Fin m × Fin n => (corner m n q.1 q.2).isSome) =
      ({i₀} ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ {j₀}) := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter]
    simp only [corner, i₀, j₀, Finset.mem_union, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_univ, Fin.ext_iff, true_and, and_true]
    split <;> simp_all
  have e' : (({i₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n))) ∩
      (Finset.univ ×ˢ {j₀}) = {(i₀, j₀)} := by
    ext ⟨i, j⟩
    simp [eq_comm]
  have := Finset.card_union_add_card_inter (({i₀} : Finset (Fin m)) ×ˢ (Finset.univ :
    Finset (Fin n))) (Finset.univ ×ˢ {j₀})
  rw [← e, e'] at this
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul, mul_one] at this
  rw [rods]
  omega

/-- x.geo.rigidity.grid.solution. (a) The braced grid is infinitesimally rigid if and only if the
graph of the columns and rows is connected. (b) The smallest number of diagonal rods is `m+n-1`. -/
theorem grids (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ B : Bracing m n, InfRigid (grid B) pos ↔ (braces B).Connected) ∧
      IsLeast {k | ∃ B : Bracing m n, InfRigid (grid B) pos ∧ rods B = k} (m + n - 1) := by
  refine ⟨fun B => ⟨connected_of_rigid hm B, rigid_of_connected B⟩, ?_, ?_⟩
  · exact ⟨corner m n, rigid_of_connected _ (corner_connected hm hn), corner_rods hm hn⟩
  · rintro k ⟨B, hr, rfl⟩
    exact lower B (connected_of_rigid hm B hr)

end Arche.Lessons.Rigidity.Grid
