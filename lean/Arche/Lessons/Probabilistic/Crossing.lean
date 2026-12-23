import Arche.Lessons.Probabilistic.Shared
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Crossing
open Shared

section Core
variable {V ε : Type*} [Fintype V]

omit [Fintype V] in
/-- The crossing data of a drawing in which the vertices `ends e` are the two ends of the edge `e`
and `X` lists each crossing pair of edges once. If the parts of the drawing without crossings
have at most three times as many edges as vertices, the weak bound holds for every part. -/
lemma weak (E : Finset ε) (ends : ε → Finset V) (X : Finset (ε × ε))
    (plane : ∀ (S : Finset V) (F : Finset ε), F ⊆ E → (∀ e ∈ F, ends e ⊆ S) →
      (∀ x ∈ X, ¬ (x.1 ∈ F ∧ x.2 ∈ F)) → F.card ≤ 3 * S.card) (S : Finset V) :
    (E.filter fun e => ends e ⊆ S).card ≤
      (X.filter fun x => ends x.1 ⊆ S ∧ ends x.2 ⊆ S).card + 3 * S.card := by
  -- remove one edge from each crossing pair
  set E' := E.filter fun e => ends e ⊆ S
  set X' := X.filter fun x => ends x.1 ⊆ S ∧ ends x.2 ⊆ S
  have h := plane S (E' \ X'.image Prod.fst) (sdiff_subset.trans (filter_subset _ _))
    (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) (by
      rintro x hx ⟨h1, h2⟩
      refine (mem_sdiff.mp h1).2 (mem_image_of_mem _ (mem_filter.mpr ⟨hx, ?_, ?_⟩))
      · exact (mem_filter.mp (mem_sdiff.mp h1).1).2
      · exact (mem_filter.mp (mem_sdiff.mp h2).1).2)
  have a := le_card_sdiff (X'.image Prod.fst) E'
  have b : (X'.image Prod.fst).card ≤ X'.card := card_image_le
  omega

/-- The means of both sides of the weak bound for a random part. -/
lemma random (E : Finset ε) (ends : ε → Finset V) (X : Finset (ε × ε))
    (two : ∀ e ∈ E, (ends e).card = 2)
    (four : ∀ x ∈ X, x.1 ∈ E ∧ x.2 ∈ E ∧ Disjoint (ends x.1) (ends x.2))
    (bound : ∀ S : Finset V, (E.filter fun e => ends e ⊆ S).card ≤
      (X.filter fun x => ends x.1 ⊆ S ∧ ends x.2 ⊆ S).card + 3 * S.card)
    (p : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    p ^ 2 * E.card ≤ p ^ 4 * X.card + 3 * p * Fintype.card V := by
  let q : V → ℝ := fun _ => p
  have edges : mean q (fun S => ((E.filter fun e => ends e ⊆ S).card : ℝ)) = p ^ 2 * E.card := by
    rw [mean_card q E fun e S => ends e ⊆ S]
    rw [sum_congr rfl (g := fun _ => p ^ 2) fun e he => by
      rw [contains, prod_const, two e he]]
    simp [mul_comm]
  have pairs : mean q (fun S => ((X.filter fun x => ends x.1 ⊆ S ∧ ends x.2 ⊆ S).card : ℝ)) =
      p ^ 4 * X.card := by
    rw [mean_card q X fun x S => ends x.1 ⊆ S ∧ ends x.2 ⊆ S]
    rw [sum_congr rfl (g := fun _ => p ^ 4) fun x hx => by
      obtain ⟨h1, h2, h3⟩ := four x hx
      simp_rw [← union_subset_iff]
      rw [contains, prod_const, card_union_of_disjoint h3, two _ h1, two _ h2]]
    simp [mul_comm]
  have vertices : mean q (fun S => (S.card : ℝ)) = p * Fintype.card V := by
    have := mean_card q univ (fun v S => {v} ⊆ S)
    simp only [contains, prod_const, card_singleton, pow_one, sum_const, card_univ,
      nsmul_eq_mul, q] at this
    rw [mul_comm]
    simpa [q] using this
  have means := mean_mono (p := q) (fun _ => p0) (fun _ => p1)
    (f := fun S => ((E.filter fun e => ends e ⊆ S).card : ℝ))
    (g := fun S => ((X.filter fun x => ends x.1 ⊆ S ∧ ends x.2 ⊆ S).card : ℝ) + 3 * S.card)
    fun S => by exact_mod_cast bound S
  rw [mean_add, mean_mul, edges, pairs, vertices] at means
  linarith

/-- The strong bound from the weak one, with `p = 4 n / e`. -/
lemma strong (E : Finset ε) (ends : ε → Finset V) (X : Finset (ε × ε))
    (two : ∀ e ∈ E, (ends e).card = 2)
    (four : ∀ x ∈ X, x.1 ∈ E ∧ x.2 ∈ E ∧ Disjoint (ends x.1) (ends x.2))
    (bound : ∀ S : Finset V, (E.filter fun e => ends e ⊆ S).card ≤
      (X.filter fun x => ends x.1 ⊆ S ∧ ends x.2 ⊆ S).card + 3 * S.card)
    (hn : 1 ≤ Fintype.card V) (he : 4 * Fintype.card V ≤ E.card) :
    (E.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ X.card := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have he' : (4 : ℝ) * Fintype.card V ≤ E.card := by exact_mod_cast he
  have e0 : (0 : ℝ) < E.card := by linarith
  set n : ℝ := (Fintype.card V : ℝ)
  set e : ℝ := (E.card : ℝ)
  have h := random E ends X two four bound (4 * n / e) (by positivity) ((div_le_one e0).mpr he')
  have p0 : 0 < 4 * n / e := by positivity
  have h' : e / (4 * n / e) ^ 2 - 3 * n / (4 * n / e) ^ 3 ≤ X.card := by
    generalize 4 * n / e = p at h p0
    rw [show e / p ^ 2 - 3 * n / p ^ 3 = (p ^ 2 * e - 3 * p * n) / p ^ 4 by field_simp,
      div_le_iff₀ (by positivity)]
    linarith
  refine le_trans (le_of_eq ?_) h'
  field_simp
  ring

end Core

/-- A drawing of a finite simple graph in the plane, given by the graph and by the relation that
two edges cross. Edges with a common end do not cross. The last field is Euler's formula in the
form in which the statement uses it, for all parts of the drawing: a part without crossings that
has `n ≥ 3` vertices has at most `3 n - 6` edges. -/
structure Drawing (V : Type*) [Fintype V] where
  graph : SimpleGraph V
  Cross : Sym2 V → Sym2 V → Prop
  symm : Std.Symm Cross
  ends : ∀ e ∈ graph.edgeSet, ∀ f ∈ graph.edgeSet, Cross e f → ∀ v, ¬ (v ∈ e ∧ v ∈ f)
  euler : ∀ (S : Finset V) (F : Finset (Sym2 V)), (∀ e ∈ F, e ∈ graph.edgeSet ∧ ∀ v ∈ e, v ∈ S) →
    (∀ e ∈ F, ∀ f ∈ F, ¬ Cross e f) → 3 ≤ S.card → F.card + 6 ≤ 3 * S.card

variable {V : Type*} [Fintype V] (G : Drawing V)

/-- The unordered pairs of edges that cross. -/
def Drawing.pairs : Finset (Sym2 (Sym2 V)) :=
  univ.filter fun x => ∃ e ∈ G.graph.edgeSet, ∃ f ∈ G.graph.edgeSet, G.Cross e f ∧ x = s(e, f)

/-- The number of pairs of edges that cross. -/
def Drawing.cr : ℕ := G.pairs.card

lemma cardEnds (e : Sym2 V) (he : e ∈ G.graph.edgeSet) :
    (univ.filter fun v => v ∈ e).card = 2 := by
  have : (univ.filter fun v => v ∈ e) = e.toFinset := by ext; simp
  rw [this]; exact Sym2.card_toFinset_of_not_isDiag e (G.graph.not_isDiag_of_mem_edgeSet he)

/-- For at most two vertices there is at most one edge, so in all cases a part without crossings
has at most three times as many edges as vertices. -/
lemma Drawing.plane (S : Finset V) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ G.graph.edgeSet ∧ ∀ v ∈ e, v ∈ S)
    (hX : ∀ e ∈ F, ∀ f ∈ F, ¬ G.Cross e f) : F.card ≤ 3 * S.card := by
  rcases le_or_gt 3 S.card with h | h
  · have := G.euler S F hF hX h; omega
  have inj : F.card ≤ (powersetCard 2 S).card := by
    refine card_le_card_of_injOn (fun e => univ.filter fun v => v ∈ e) ?_ ?_
    · intro e he
      exact mem_coe.mpr (mem_powersetCard.mpr
        ⟨fun v hv => (hF e he).2 v (mem_filter.mp hv).2, cardEnds G e (hF e he).1⟩)
    · intro e _ f _ h
      refine Sym2.ext fun v => ?_
      have := congrArg (fun T => v ∈ T) h
      simpa using this
  rw [card_powersetCard] at inj
  have : S.card.choose 2 ≤ 3 * S.card := by
    interval_cases S.card <;> decide
  omega

/-- comb.probabilistic.crossing.proof. Both bounds for the crossing data of a drawing. -/
theorem crossing :
    (G.graph.edgeFinset.card : ℤ) - 3 * Fintype.card V ≤ G.cr ∧
    (1 ≤ Fintype.card V → 4 * Fintype.card V ≤ G.graph.edgeFinset.card →
      (G.graph.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ G.cr) := by
  let ends (e : Sym2 V) : Finset V := univ.filter fun v => v ∈ e
  -- each crossing pair in one of its two orders
  let X : Finset (Sym2 V × Sym2 V) := G.pairs.image Quot.out
  have out (x : Sym2 (Sym2 V)) : s((Quot.out x).1, (Quot.out x).2) = x := Quot.out_eq x
  have cardX : X.card = G.cr :=
    card_image_of_injective _ fun x y h => by rw [← out x, ← out y, h]
  have inX (x) (hx : x ∈ X) : x.1 ∈ G.graph.edgeSet ∧ x.2 ∈ G.graph.edgeSet ∧ G.Cross x.1 x.2 := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨e, he, f, hf, hc, e'⟩ := (mem_filter.mp hy).2
    rw [← out y] at e'
    rcases Sym2.eq_iff.mp e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨he, hf, hc⟩
    · rw [h1, h2]; exact ⟨hf, he, G.symm.symm _ _ hc⟩
  have plane : ∀ (S : Finset V) (F : Finset (Sym2 V)), F ⊆ G.graph.edgeFinset →
      (∀ e ∈ F, ends e ⊆ S) → (∀ x ∈ X, ¬ (x.1 ∈ F ∧ x.2 ∈ F)) → F.card ≤ 3 * S.card := by
    intro S F hF hS hX
    refine G.plane S F (fun e he => ⟨by simpa using hF he, fun v hv =>
      hS e he (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩) fun e he f hf hc => ?_
    have hy : s(e, f) ∈ G.pairs := mem_filter.mpr
      ⟨mem_univ _, e, by simpa using hF he, f, by simpa using hF hf, hc, rfl⟩
    refine hX _ (mem_image_of_mem _ hy) ?_
    rcases Sym2.eq_iff.mp (out s(e, f)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨he, hf⟩
    · rw [h1, h2]; exact ⟨hf, he⟩
  have bound := weak G.graph.edgeFinset ends X plane
  refine ⟨?_, fun hn he => ?_⟩
  · have := bound univ
    simp only [subset_univ, and_self, filter_true, card_univ, cardX] at this
    omega
  · rw [← cardX]
    refine strong G.graph.edgeFinset ends X (fun e he => cardEnds G e (by simpa using he))
      (fun x hx => ?_) bound hn he
    obtain ⟨h1, h2, h3⟩ := inX x hx
    refine ⟨by simpa using h1, by simpa using h2, disjoint_left.mpr fun v hv hv' => ?_⟩
    exact G.ends _ h1 _ h2 h3 v ⟨(mem_filter.mp hv).2, (mem_filter.mp hv').2⟩

end Arche.Lessons.Probabilistic.Crossing
