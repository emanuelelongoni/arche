import Arche.Lessons.ZeroKnowledge.NonIsomorphism
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# A hexagon and two triangles (logic.interactive.eg-hexagon)

The vertices `1, …, 6` of the atom are `0, …, 5` here.
-/

namespace Arche.Lessons.ZeroKnowledge.Hexagon

open scoped ENNReal
open Repetition Shared NonIsomorphism

/-- The graph with the edges of the list `l`. -/
def ofEdges (l : List (Fin 6 × Fin 6)) : Graph 6 :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ l

instance (l : List (Fin 6 × Fin 6)) : DecidableRel (ofEdges l).Adj := fun x y =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj (fun x y => (x, y) ∈ l) x y).symm

/-- `12, 23, 34, 45, 56, 61`. -/
abbrev hexagon : Graph 6 := ofEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]
/-- The triangles `123` and `456`. -/
abbrev triangles : Graph 6 := ofEdges [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]
/-- `14, 46, 61, 23, 35, 52`. -/
abbrev H : Graph 6 := ofEdges [(0, 3), (3, 5), (5, 0), (1, 2), (2, 4), (4, 1)]
/-- `13, 35, 52, 26, 64, 41`. -/
abbrev hexagon' : Graph 6 := ofEdges [(0, 2), (2, 4), (4, 1), (1, 5), (5, 3), (3, 0)]

/-- The permutation that sends `1, 2, 3, 4, 5, 6` to `1, 3, 5, 2, 6, 4`. -/
def φ : Perm 6 := ⟨![0, 2, 4, 1, 5, 3], ![0, 3, 1, 5, 2, 4], by decide, by decide⟩
/-- `1, 2, 3, 4, 5, 6 ↦ 1, 4, 6, 2, 3, 5`. -/
def ψ : Perm 6 := ⟨![0, 3, 5, 1, 2, 4], ![0, 3, 4, 1, 5, 2], by decide, by decide⟩

lemma shuffle_eq {σ : Perm 6} {G G' : Graph 6} (h : ∀ x y, G'.Adj (σ x) (σ y) ↔ G.Adj x y) :
    shuffle σ G = G' := by
  ext x y
  obtain ⟨x, rfl⟩ := σ.surjective x
  obtain ⟨y, rfl⟩ := σ.surjective y
  rw [shuffle_adj, h]

/-! ### Two different graphs -/

/-- Both graphs have six edges, and all degrees are `2`. -/
theorem same_degrees : hexagon.edgeFinset.card = 6 ∧ triangles.edgeFinset.card = 6 ∧
    (∀ x, hexagon.degree x = 2) ∧ ∀ x, triangles.degree x = 2 := by decide +kernel

/-- What can be reached from `x` stays in a set that contains `x` and is closed under edges. -/
lemma reach_closed {G : Graph 6} (s : Fin 6 → Prop) (hs : ∀ x y, G.Adj x y → s x → s y) {x y : Fin 6}
    (h : G.Reachable x y) (hx : s x) : s y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | cons e _ ih => exact ih (hs _ _ e hx)

/-- From `1` one can only reach `1`, `4` and `6` in `H`. -/
theorem reach (v : Fin 6) : H.Reachable 0 v ↔ v = 0 ∨ v = 3 ∨ v = 5 := by
  constructor
  · exact fun h => reach_closed (fun v => v = 0 ∨ v = 3 ∨ v = 5) (by decide) h (.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)

lemma H_triangles : shuffle ψ triangles = H := shuffle_eq (by decide)

lemma hexagon_connected : hexagon.Connected := by
  have step {x y : Fin 6} (h : hexagon.Reachable 0 x) (e : hexagon.Adj x y) :
      hexagon.Reachable 0 y := h.trans e.reachable
  have h₁ : hexagon.Reachable 0 1 := step (.refl _) (by decide)
  have h₂ : hexagon.Reachable 0 2 := step h₁ (by decide)
  have h₃ : hexagon.Reachable 0 3 := step h₂ (by decide)
  have h₄ : hexagon.Reachable 0 4 := step h₃ (by decide)
  have h₅ : hexagon.Reachable 0 5 := step h₄ (by decide)
  have all (x : Fin 6) : hexagon.Reachable 0 x := by
    fin_cases x
    exacts [.refl _, h₁, h₂, h₃, h₄, h₅]
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

lemma triangles_not_connected : ¬ triangles.Connected := fun h =>
  absurd (reach_closed (fun v => v = 0 ∨ v = 1 ∨ v = 2) (by decide) (h.preconnected 0 3) (.inl rfl))
    (by decide)

/-- A shuffled copy is connected if and only if the graph is. -/
lemma connected_shuffle (σ : Perm 6) (G : Graph 6) : (shuffle σ G).Connected ↔ G.Connected := by
  have one (σ : Perm 6) (G : Graph 6) (h : G.Connected) : (shuffle σ G).Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := σ.surjective x
    obtain ⟨y, rfl⟩ := σ.surjective y
    exact (h.preconnected x y).map ⟨σ, fun e => (shuffle_adj σ G _ _).mpr e⟩
  refine ⟨fun h => ?_, one σ G⟩
  have := one σ⁻¹ _ h
  rwa [shuffle_inv rfl] at this

lemma different : ¬ Isomorphic hexagon triangles := by
  rintro ⟨σ, h⟩
  exact triangles_not_connected (h ▸ (connected_shuffle σ hexagon).mpr hexagon_connected)

open Classical in
/-- The prover answers `1` if the graph is not connected. -/
noncomputable def test : Prover 6 := fun _ K => decide (¬ K.Connected)

/-- He is right in every round, for all choices of the verifier. -/
lemma test_right (past) (c : Choice 6) : Right hexagon triangles test past c := by
  classical
  obtain ⟨b, σ⟩ := c
  cases b
  · exact decide_eq_false (not_not.mpr ((connected_shuffle σ hexagon).mpr hexagon_connected))
  · exact decide_eq_true fun h => triangles_not_connected ((connected_shuffle σ triangles).mp h)

/-- For `H` he answers `1`. -/
lemma test_H (past) : test past H = true := by
  have h := test_right past (true, ψ)
  change test past (shuffle ψ triangles) = true at h
  rwa [H_triangles] at h

/-! ### Two equal graphs -/

lemma φ_hexagon : shuffle φ hexagon = hexagon' := shuffle_eq (by decide)

/-- The symmetry of the hexagon with `1 ↦ a` and `2 ↦ b`, for `a`, `b` joined. -/
def turn (a b : Fin 6) (h : hexagon.Adj a b) : Perm 6 :=
  ⟨fun x => a + x * (b - a), fun y => (y - a) * (b - a), by revert a b; decide,
    by revert a b; decide⟩

/-- Twelve permutations map the hexagon to itself: such a permutation is given by the images of `1`
and `2`, and these can be any two joined vertices. -/
lemma twelve_self : copies hexagon hexagon = 12 := by
  classical
  have pairs : (Finset.univ.filter fun p : Fin 6 × Fin 6 => hexagon.Adj p.1 p.2).card = 12 := by
    decide
  have adj {σ : Perm 6} (e : shuffle σ hexagon = hexagon) (x y : Fin 6) :
      hexagon.Adj (σ x) (σ y) ↔ hexagon.Adj x y := by
    conv_lhs => rw [← e, shuffle_adj]
  -- The second neighbour of `b` is determined by the first one.
  have next : ∀ a b : Fin 6, hexagon.Adj a b → ∀ c, hexagon.Adj b c → c ≠ a →
      ∀ d, hexagon.Adj b d → d ≠ a → c = d := by decide +kernel
  rw [← pairs, copies]
  refine Finset.card_bij (fun σ _ => (σ 0, σ 1)) (fun σ hσ => ?_) (fun σ hσ τ hτ e => ?_)
    fun p hp => ⟨turn p.1 p.2 (Finset.mem_filter.mp hp).2, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (adj (Finset.mem_filter.mp hσ).2 0 1).mpr (by decide)⟩
  · have hσ' := adj (Finset.mem_filter.mp hσ).2
    have hτ' := adj (Finset.mem_filter.mp hτ).2
    have go (x y z : Fin 6) (hxy : hexagon.Adj x y) (hyz : hexagon.Adj y z) (hne : z ≠ x)
        (hx : σ x = τ x) (hy : σ y = τ y) : σ z = τ z :=
      next (σ x) (σ y) ((hσ' _ _).mpr hxy) _ ((hσ' _ _).mpr hyz) (σ.injective.ne hne) _
        (hy ▸ (hτ' _ _).mpr hyz) (hx ▸ τ.injective.ne hne)
    obtain ⟨e₀, e₁⟩ := Prod.mk.inj e
    have e₂ := go 0 1 2 (by decide) (by decide) (by decide) e₀ e₁
    have e₃ := go 1 2 3 (by decide) (by decide) (by decide) e₁ e₂
    have e₄ := go 2 3 4 (by decide) (by decide) (by decide) e₂ e₃
    have e₅ := go 3 4 5 (by decide) (by decide) (by decide) e₃ e₄
    ext x
    fin_cases x
    exacts [congrArg _ e₀, congrArg _ e₁, congrArg _ e₂, congrArg _ e₃, congrArg _ e₄,
      congrArg _ e₅]
  · have sym : ∀ a b : Fin 6, hexagon.Adj a b → ∀ x y,
        hexagon.Adj (a + x * (b - a)) (a + y * (b - a)) ↔ hexagon.Adj x y := by decide +kernel
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      shuffle_eq (sym _ _ (Finset.mem_filter.mp hp).2)⟩
  · refine Prod.ext ?_ ?_
    · change p.1 + 0 * (p.2 - p.1) = p.1; simp
    · change p.1 + 1 * (p.2 - p.1) = p.2; simp

/-- For each `K = τ(G₀)` the map `σ ↦ τ σ` is a bijection of the permutations with `σ(G₀) = G₀` onto
those with `σ(G₀) = K`. -/
lemma twelve {K : Graph 6} (h : Isomorphic hexagon K) : copies hexagon K = 12 := by
  classical
  obtain ⟨τ, rfl⟩ := h
  rw [← twelve_self, copies, copies]
  symm
  refine Finset.card_bij (fun σ _ => τ * σ) (fun σ hσ => ?_) (fun _ _ _ _ => mul_left_cancel)
    fun σ hσ => ⟨τ⁻¹ * σ, ?_, by simp⟩
  · rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, by rw [shuffle_mul, hσ.2]⟩
  · rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, by rw [shuffle_mul, hσ.2, shuffle_inv rfl]⟩

/-- The number of the possible graphs. -/
noncomputable def shapes {n : ℕ} (G : Graph n) : ℕ :=
  open Classical in (Finset.univ.filter fun K => Isomorphic G K).card

/-- If each possible graph comes from `k` permutations, there are `n! / k` possible graphs. -/
lemma count_graphs {n k : ℕ} {G : Graph n} (h : ∀ K, Isomorphic G K → copies G K = k) :
    shapes G * k = Fintype.card (Perm n) := by
  classical
  have zero (K : Graph n) (hK : ¬ Isomorphic G K) : copies G K = 0 := by
    unfold copies
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ _ e => hK ⟨σ, e⟩)
  rw [← sum_copies G, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun K => Isomorphic G K),
    Finset.sum_eq_zero (s := Finset.univ.filter fun K => ¬ Isomorphic G K)
      fun K hK => zero K (Finset.mem_filter.mp hK).2,
    Finset.sum_congr rfl fun K hK => h K (Finset.mem_filter.mp hK).2, Finset.sum_const, add_zero,
    smul_eq_mul, shapes]

/-- Whoever sees `K` knows no more about `b` than before. -/
lemma equally_likely {n : ℕ} {G₀ G₁ : Graph n} (h : Isomorphic G₀ G₁) (K : Graph n) :
    prob (uniform (Choice n)) (fun c => K = sent G₀ G₁ c ∧ false = c.1) =
      prob (uniform (Choice n)) fun c => K = sent G₀ G₁ c ∧ true = c.1 := by
  rw [sent_with h, sent_with h]

/-- There are `720 / 12 = 60` possible graphs. -/
lemma sixty : shapes hexagon = 60 := by
  have h : shapes hexagon * 12 = Fintype.card (Perm 6) := count_graphs (k := 12) fun K hK => twelve hK
  have e : Fintype.card (Perm 6) = 720 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  rw [e] at h
  omega

/-- logic.interactive.eg-hexagon. First part: the two graphs have six edges and all degrees `2`; `H`
consists of two triangles, and from `1` one can only reach `4` and `6`; the prover who tests whether
the graph is connected answers `1` for `H` and is right in every round. Second part: the second
hexagon is `φ(G₀)`; for each of the `60` possible graphs there are `12` permutations for each of the
two hexagons, so both values of `b` are equally likely for each `K`; and every prover is right in
ten rounds with probability `2 ^ (-10) < 0.001`. -/
theorem example_hexagon :
    ((hexagon.edgeFinset.card = 6 ∧ triangles.edgeFinset.card = 6 ∧
        (∀ x, hexagon.degree x = 2) ∧ ∀ x, triangles.degree x = 2) ∧
      (∀ v, H.Reachable 0 v ↔ v = 0 ∨ v = 3 ∨ v = 5) ∧ shuffle ψ triangles = H ∧
      ¬ Isomorphic hexagon triangles ∧ (∀ past, test past H = true) ∧
      (∀ past c, Right hexagon triangles test past c) ∧
      ∀ t, success hexagon triangles test t = 1) ∧
    (shuffle φ hexagon = hexagon' ∧
      shapes hexagon = 60 ∧
      (∀ K, Isomorphic hexagon K → copies hexagon K = 12 ∧ copies hexagon' K = 12) ∧
      (∀ K, prob (uniform (Choice 6)) (fun c => K = sent hexagon hexagon' c ∧ false = c.1) =
        prob (uniform (Choice 6)) fun c => K = sent hexagon hexagon' c ∧ true = c.1) ∧
      ∀ P : Prover 6, success hexagon hexagon' P 10 = 2⁻¹ ^ 10 ∧
        success hexagon hexagon' P 10 < ENNReal.ofReal 0.001) := by
  have iso : Isomorphic hexagon hexagon' := ⟨φ, φ_hexagon⟩
  refine ⟨⟨same_degrees, reach, H_triangles, different, test_H, test_right, fun t => ?_⟩,
    φ_hexagon, sixty, fun K hK => ⟨twelve hK, ?_⟩, fun K => ?_, fun P => ⟨success_eq iso P 10, ?_⟩⟩
  · rw [success, ← one_pow t]
    exact fix_the_past_eq _ _ _
      (fun past => prob_eq_one.mpr fun c _ => test_right past c) [] t
  · rw [← φ_hexagon, copies_shuffle, twelve hK]
  · exact equally_likely iso K
  · rw [success_eq iso, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_pow (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Arche.Lessons.ZeroKnowledge.Hexagon
