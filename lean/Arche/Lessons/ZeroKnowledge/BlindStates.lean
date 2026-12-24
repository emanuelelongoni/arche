import Arche.Lessons.ZeroKnowledge.BlindVerifier

/-!
# Tools for the verifier of the blind test

The mean over all orders of a list, the words for pairs of graphs, and the states and actions of the
verifier of `BlindVerifier.lean` when the word consists of two graphs.
-/

namespace Arche.Lessons.ZeroKnowledge.BlindStates

open Function Polynomial Arche.Lessons.Complexity
open Arche.Lessons.SumCheck.IP Arche.Lessons.Complexity.GraphsCode
open TauCeti.BitString (pair)
open Shared BlindVerifier

variable {N : ℕ}

/-! ### A mean over all orders of a list -/

/-- Choose the entries of `l` one after the other, each time uniformly among those that are left, and
take the mean of `F` at the order in which they were chosen, after `o`. -/
noncomputable def mean (F : List (Fin N) → ℝ) : ℕ → List (Fin N) → List (Fin N) → ℝ
  | 0, _, o => F o
  | m + 1, l, o => (l.map fun v => mean F m (l.erase v) (o ++ [v])).sum / (m + 1 : ℕ)

/-- The mean does not depend on the order in which the list is given. -/
lemma mean_perm (F : List (Fin N) → ℝ) (m : ℕ) {l l' : List (Fin N)} (h : l.Perm l')
    (o : List (Fin N)) : mean F m l o = mean F m l' o := by
  induction m generalizing l l' o with
  | zero => rfl
  | succ m ih =>
    simp only [mean]
    rw [(h.map _).sum_eq]
    congr 3; funext v
    exact ih (h.erase v) _

/-- Rename the entries by a permutation `φ`: this is the bijection `σ ↦ σ φ` of the prose. -/
lemma mean_rename (F : List (Fin N) → ℝ) (φ : Perm N) (m : ℕ) (l o : List (Fin N)) :
    mean F m (l.map φ) (o.map φ) = mean (fun o => F (o.map φ)) m l o := by
  induction m generalizing l o with
  | zero => rfl
  | succ m ih =>
    simp only [mean, List.map_map]
    congr 3; funext v
    rw [comp_apply, ← ih, ← List.map_erase φ.injective, List.map_append]; rfl

/-- If two values add up to at most `K` everywhere, so do the means. -/
lemma mean_add {F G : List (Fin N) → ℝ} {K : ℝ} (h : ∀ o, F o + G o ≤ K) (m : ℕ)
    (l o : List (Fin N)) (hl : l.length = m) : mean F m l o + mean G m l o ≤ K := by
  induction m generalizing l o with
  | zero => exact h o
  | succ m ih =>
    simp only [mean]
    rw [← add_div, ← List.sum_map_add, div_le_iff₀ (by positivity)]
    refine (List.sum_le_length_nsmul _ K ?_).trans (by simp [hl, mul_comm])
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ih _ _ (by rw [List.length_erase_of_mem hv, hl]; rfl)

lemma mean_nonneg {F : List (Fin N) → ℝ} (h : ∀ o, 0 ≤ F o) (m : ℕ) (l o : List (Fin N)) :
    0 ≤ mean F m l o := by
  induction m generalizing l o with
  | zero => exact h o
  | succ m ih =>
    refine div_nonneg (List.sum_nonneg fun r hr => ?_) (Nat.cast_nonneg _)
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact ih _ _

/-- A sum over the places of a list, counted from `1`. -/
lemma sum_places {β : Type} (l : List β) (h : β → ℝ) (g : ℕ → ℝ)
    (hg : ∀ i (hi : i < l.length), g (i + 1) ≤ h l[i]) :
    ∑ r ∈ Finset.Icc 1 l.length, g r ≤ (l.map h).sum := by
  have e : (l.map h).sum = ∑ i : Fin l.length, h l[i] := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp
  rw [e, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Finset.sum_range]
  exact Finset.sum_le_sum fun i _ => by rw [add_comm]; exact hg i i.2

/-! ### The word `x` consists of two graphs -/

/-- The problem: the pairs of graphs with the vertices `0, …, N - 1` that are not isomorphic. -/
def nonIso : Language Bool :=
  {x | ∃ (N : ℕ) (G₀ G₁ : Graph N), x = pair (graphWord G₀) (graphWord G₁) ∧ ¬ Isomorphic G₀ G₁}

lemma ones_injective : Injective (fun i : Fin N => ones i) := fun _ _ h =>
  Fin.ext (ones_inj h)

/-- A list of vertices, written with ones. -/
def names (l : List (Fin N)) : List Word := l.map fun i : Fin N => ones i

lemma range_matrix' (G : Graph N) : range (matrix G) = names (List.finRange N) := by
  rw [range_matrix, List.ofFn_eq_map]; rfl

lemma vertices_eq (G₀ G₁ : Graph N) :
    vertices (pair (graphWord G₀) (graphWord G₁)) = names (List.finRange N) := by
  rw [vertices, first, cut_pair, readList_graphWord, range_matrix']

lemma valid_pair (hN : N ≠ 0) (G₀ G₁ : Graph N) :
    valid (pair (graphWord G₀) (graphWord G₁)) = true := by
  simp only [valid, first, second, cut_pair, readList_graphWord, rewrite_matrix, range_matrix']
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
  simpa [names] using hN

/-- Every word that the verifier does not reject at once consists of two graphs. -/
lemma valid_iff {x : Word} (h : valid x = true) :
    ∃ N ≠ 0, ∃ G₀ G₁ : Graph N, x = pair (graphWord G₀) (graphWord G₁) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hx, hl, hne⟩ := h
  have cast {n m : ℕ} (e : n = m) (G : Graph m) : ∃ G' : Graph n, graphWord G' = graphWord G := by
    subst e; exact ⟨G, rfl⟩
  obtain ⟨G', hG'⟩ := cast hl (readGraph (second x))
  refine ⟨_, ?_, readGraph (first x), G', ?_⟩
  · intro e
    rw [List.length_eq_zero_iff.mp e] at hne
    simp at hne
  · rw [hG', graphWord_readGraph, graphWord_readGraph, hx]

open Classical in
/-- The matrix of `G` with the vertices in the order `o`. -/
noncomputable def matrixWord (G : Graph N) (o : List (Fin N)) : Word :=
  listWord (o.map fun i => o.map fun j => decide (G.Adj i j))

lemma message_eq (G₀ G₁ : Graph N) (b : ℕ) (o : List (Fin N)) :
    message (pair (graphWord G₀) (graphWord G₁)) b (names o) =
      matrixWord (side G₀ G₁ (decide (b = 2))) o := by
  classical
  simp only [message, first, second, cut_pair, readList_graphWord, matrixWord, table, names,
    List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
  generalize decide (b = 2) = d
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases d <;> simp [side, joined_matrix]

/-- The matrix of `φ(G)` in the order `φ(o)` is that of `G` in the order `o`. -/
lemma matrixWord_shuffle (φ : Perm N) (G : Graph N) (o : List (Fin N)) :
    matrixWord (shuffle φ G) (o.map φ) = matrixWord G o := by
  classical
  simp only [matrixWord, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => List.map_congr_left fun j _ => ?_
  simp only [comp_apply, shuffle_adj]

lemma length_matrixWord (G : Graph N) (o : List (Fin N)) :
    (matrixWord G o).length = 1 + o.length * (2 * o.length + 2) := by
  classical
  rw [matrixWord, listWord, TauCeti.BitString.length_encodeList, List.map_map]
  congr 1
  rw [List.map_congr_left (g := fun _ => 2 * o.length + 2) fun i _ => by
    simp only [comp_apply, TauCeti.BitString.length_delim, List.length_map]; omega]
  simp

lemma graphWord_eq (G : Graph N) : graphWord G = matrixWord G (List.finRange N) := by
  classical
  simp only [graphWord, matrixWord, List.ofFn_eq_map]

/-- An order of all vertices is a permutation. -/
lemma exists_perm {o : List (Fin N)} (ho : o.Perm (List.finRange N)) :
    ∃ σ : Perm N, o = (List.finRange N).map σ := by
  have hl : o.length = N := by simpa using ho.length_eq
  have hn : o.Nodup := ho.nodup_iff.mpr (List.nodup_finRange N)
  let f (i : Fin N) : Fin N := o[i.val]'(by rw [hl]; exact i.2)
  have hf : Injective f := fun i j e => Fin.ext ((hn.getElem_inj_iff).mp e)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    List.ext_getElem (by simp [hl]) fun i h₁ h₂ => by simp [f]⟩

/-- An order of all vertices is a permutation, so two equal matrices give an isomorphism. -/
lemma iso_of_matrixWord {G₀ G₁ : Graph N} {o o' : List (Fin N)} (ho : o.Perm (List.finRange N))
    (ho' : o'.Perm (List.finRange N)) (h : matrixWord G₀ o = matrixWord G₁ o') :
    Isomorphic G₀ G₁ := by
  classical
  have h' : (o.map fun i => o.map fun j => decide (G₀.Adj i j)) =
      o'.map fun i => o'.map fun j => decide (G₁.Adj i j) := by
    have := congrArg readList h
    simpa only [matrixWord, readList_listWord] using this
  obtain ⟨σ, rfl⟩ := exists_perm ho
  obtain ⟨τ, rfl⟩ := exists_perm ho'
  simp only [List.map_map] at h'
  have adj (i j : Fin N) : G₀.Adj (σ i) (σ j) ↔ G₁.Adj (τ i) (τ j) := by
    have h₁ := (List.map_inj_left.mp h') i (List.mem_finRange i)
    have h₂ := (List.map_inj_left.mp h₁) j (List.mem_finRange j)
    exact decide_eq_decide.mp h₂
  refine ⟨τ * σ⁻¹, ?_⟩
  ext x y
  obtain ⟨x, rfl⟩ := (τ * σ⁻¹).surjective x
  obtain ⟨y, rfl⟩ := (τ * σ⁻¹).surjective y
  rw [shuffle_adj]
  have := adj (σ⁻¹ x) (σ⁻¹ y)
  simpa using this

/-! ### The states -/

/-- After the numbers `cs` there are `c` complete permutations, the last choice was `b`, the vertices
`l` are not yet used, and those of `o` are placed. (When `l` becomes empty, the permutation is
complete and `c` is raised.) -/
def At (cs : List ℕ) (c b : ℕ) (l o : List (Fin N)) : Prop :=
  state (names (List.finRange N)) cs = (if l = [] then c + 1 else c, b, names l, names o)

lemma state_append (V : List Word) (cs : List ℕ) (r : ℕ) :
    state V (cs ++ [r]) = readNumber V (state V cs) r := by simp [state]

lemma entryAt_eq (L : List Word) {i : ℕ} (hi : i < L.length) : entryAt L (i + 1) = some L[i] := by
  have : ((range L).filter fun u => decide (u.length + 1 = i + 1)) = [ones i] := by
    have hn : (range L).Nodup := by
      rw [range_eq]
      exact (List.nodup_finRange _).map fun a b h => Fin.ext (ones_inj h)
    have mem : ones i ∈ range L := by
      rw [range_eq]; exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    refine List.perm_singleton.mp ((List.perm_ext_iff_of_nodup (hn.filter _)
      (List.nodup_singleton _)).mpr fun u => ?_)
    rw [List.mem_filter, List.mem_singleton]
    constructor
    · rintro ⟨hu, e⟩
      rw [range_eq] at hu
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu
      simp only [length_ones, decide_eq_true_eq] at e
      rw [show j.val = i by omega]
    · rintro rfl; exact ⟨mem, by simp⟩
  rw [entryAt, this]
  simp [hi]


lemma names_ne {l : List (Fin N)} (h : l ≠ []) : (names l).isEmpty = false := by
  cases l
  · exact (h rfl).elim
  · rfl

lemma finRange_ne (hN : N ≠ 0) : List.finRange N ≠ [] := fun h =>
  hN (by simpa using congrArg List.length h)

/-- A number that is read between two permutations is the choice of `b`. -/
lemma at_start (hN : N ≠ 0) {cs : List ℕ} {c b : ℕ} {O : List Word}
    (h : state (names (List.finRange N)) cs = (c, b, [], O)) (r : ℕ) :
    At (cs ++ [r]) c r (List.finRange N) [] := by
  rw [At, state_append, h, ite_eq_right (finRange_ne hN)]
  rfl

/-- The place `i + 1` moves the vertex `l[i]`. -/
lemma at_pick {cs : List ℕ} {c b : ℕ} {l o : List (Fin N)} (h : At cs c b l o) (hl : l.Nodup)
    {i : ℕ} (hi : i < l.length) : At (cs ++ [i + 1]) c b (l.erase l[i]) (o ++ [l[i]]) := by
  have ne : l ≠ [] := by rintro rfl; simp at hi
  have e : entryAt (names l) (i + 1) = some (ones l[i]) := by
    rw [entryAt_eq _ (by simpa [names] using hi)]; simp [names]
  have f : (names l).filter (fun u => !decide (u = ones l[i])) = names (l.erase l[i]) := by
    rw [hl.erase_eq_filter, names, names, List.filter_map]
    congr 1
    refine List.filter_congr fun j _ => ?_
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff]
  rw [At, state_append, h, ite_eq_right ne, readNumber]
  simp only [names_ne ne, e, f, Option.elim_some]
  by_cases h' : l.erase l[i] = []
  · simp [h', names]
  · simp [h', names]

/-! ### The actions -/

section actions
variable (hN : N ≠ 0) (G₀ G₁ : Graph N) {cs : List ℕ} {ms : List Word} {c b : ℕ}
  {l o : List (Fin N)}
include hN

lemma act_choose (h : At cs c b l o) (hl : l ≠ []) :
    act (pair (graphWord G₀) (graphWord G₁), cs, ms) = .choose l.length := by
  rw [At] at h
  simp only [act, valid_pair hN, vertices_eq, h, names_ne hl, ite_true]
  simp [names]

lemma act_send (h : At cs c b [] o) (hm : ms.length = c + c) :
    act (pair (graphWord G₀) (graphWord G₁), cs, ms) =
      .send (matrixWord (side G₀ G₁ (decide (b = 2))) o) := by
  rw [At] at h
  have : ¬ c + c = c + 1 + (c + 1) := by omega
  simp only [act, valid_pair hN, vertices_eq, h, ite_true, hm, this, message_eq]
  simp [names]

lemma act_idle {O : List Word} (h : state (names (List.finRange N)) cs = (c, b, [], O))
    (hm : ms.length = c + c) :
    act (pair (graphWord G₀) (graphWord G₁), cs, ms) = idle (c, b, [], O) ms := by
  simp only [act, valid_pair hN, vertices_eq, h, ite_true, hm]
  simp

end actions

end Arche.Lessons.ZeroKnowledge.BlindStates
