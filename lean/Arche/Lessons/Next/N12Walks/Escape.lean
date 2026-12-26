import Arche.Lessons.Next.N12Walks.GraphWalk

/-!
# The chance to escape is a least energy

`Next/N12Walks/GraphWalk.lean` has the walk. Here the sum over the edges is written as a sum over the
vertices, for functions of which one is `0` outside a finite set, and the mixed term of the
theorem vanishes. The core `leastEnergy` allows an infinite graph, if only finitely many vertices lie
outside `B`: this is the form in which the theorem on closed streets needs it.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Escape
open MeasureTheory Set GraphWalk

variable {V : Type*} (G : SimpleGraph V)

/-- The product of the differences of `f` and of `g` along an edge. -/
def mixed (f g : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => (f x - f y) * (g x - g y), fun x y => by ring⟩

/-- The square of the difference of `f` along an edge. -/
def square (f : V → ℝ) : Sym2 V → ℝ := Sym2.lift ⟨fun x y => (f x - f y) ^ 2, fun x y => by ring⟩

/-- The energy of `f`: the sum of the squares `(f x - f y)²` over the edges `xy`. -/
def energy (f : V → ℝ) : ℝ := ∑ᶠ e ∈ G.edgeSet, square f e

lemma energy_eq (f : V → ℝ) : energy G f = ∑ᶠ e ∈ G.edgeSet, mixed f f e := by
  have : square f = mixed f f := by
    funext e; induction e with | _ x y => simp [square, mixed, sq]
  rw [energy, this]

lemma energy_nonneg (f : V → ℝ) : 0 ≤ energy G f :=
  finsum_nonneg fun e => finsum_nonneg fun _ => by
    induction e with | _ x y => exact sq_nonneg _

variable {G} [LF G]

open Classical in
/-- The edges at a vertex `s`. -/
lemma at_vertex (f : V → ℝ) (s : V) : (G.edgeSet ∩ Function.support (mixed f (Pi.single s 1)) ⊆
      ((nb G s).image fun y => s(s, y) : Finset (Sym2 V))) ∧
    ∑ᶠ e ∈ G.edgeSet, mixed f (Pi.single s 1) e = ∑ y ∈ nb G s, (f s - f y) := by
  have sub : G.edgeSet ∩ Function.support (mixed f (Pi.single s 1)) ⊆
      ((nb G s).image fun y => s(s, y) : Finset (Sym2 V)) := by
    rintro e ⟨he, hs⟩
    induction e with | _ x y => ?_
    have adj : G.Adj x y := he
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_nb]
    by_cases hx : x = s
    · subst hx; exact ⟨y, adj, rfl⟩
    by_cases hy : y = s
    · subst hy; exact ⟨x, adj.symm, Sym2.eq_swap⟩
    · exact absurd (by simp [mixed, hx, hy]) hs
  refine ⟨sub, ?_⟩
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := (nb G s).image fun y => s(s, y)),
    Finset.sum_image fun y _ z _ h => Sym2.congr_right.1 h]
  · refine Finset.sum_congr rfl fun y hy => ?_
    have : y ≠ s := (mem_nb.1 hy).ne'
    simp [mixed, this]
  · ext e
    refine ⟨fun h => ⟨sub h, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h.1)
    exact mem_nb.1 hy

/-- Step 1. The sum over the edges as a sum over the vertices, for `g = 0` outside a finite set. -/
lemma by_vertices (f g : V → ℝ) (S : Finset V) (hg : ∀ x ∉ S, g x = 0) :
    ∑ᶠ e ∈ G.edgeSet, mixed f g e = ∑ x ∈ S, g x * ∑ y ∈ nb G x, (f x - f y) := by
  classical
  have dec (e : Sym2 V) : mixed f g e = ∑ s ∈ S, g s * mixed f (Pi.single s 1) e := by
    have hv (x : V) : g x = ∑ s ∈ S, g s * (Pi.single s (1 : ℝ) : V → ℝ) x := by
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · exact hg x h
    induction e with | _ x y => ?_
    simp only [mixed, Sym2.lift_mk]
    rw [hv x, hv y, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have ind : ∀ e, (∑ᶠ (_ : e ∈ G.edgeSet), mixed f g e) =
      ∑ s ∈ S, g s * ∑ᶠ (_ : e ∈ G.edgeSet), mixed f (Pi.single s 1) e := by
    intro e
    by_cases h : e ∈ G.edgeSet <;> simp [h, dec]
  have finite (s : V) : (Function.support fun e => ∑ᶠ (_ : e ∈ G.edgeSet),
      mixed f (Pi.single s 1) e).Finite := by
    refine (Finset.finite_toSet _).subset ((subset_trans ?_) (at_vertex (G := G) f s).1)
    intro e he
    by_cases h : e ∈ G.edgeSet
    · simp only [Function.mem_support, h, finsum_true] at he; exact ⟨h, he⟩
    · simp [h] at he
  rw [finsum_congr ind, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_finsum, (at_vertex f s).2]
  · exact fun s _ => (finite s).subset fun e he h => he (by simp only [h, mul_zero])

/-- `W G {a} B`, the chance to reach `a` before `B`, is the least of all functions with the
values `1` at `a` and `0` on `B`, and its energy is `∑ (1 - h y)`, over the neighbours `y` of `a`. -/
lemma leastEnergy (conn : G.Connected) {a : V} {B : Set V} (ha : a ∉ B)
    (fin : Bᶜ.Finite) :
    energy G (W G {a} B) = ∑ y ∈ nb G a, W G B {a} y ∧
    ∀ f : V → ℝ, f a = 1 → (∀ b ∈ B, f b = 0) → energy G (W G {a} B) ≤ energy G f := by
  classical
  set h := W G {a} B with hh
  have disj : Disjoint {a} B := by simpa using ha
  have h_a : h a = 1 := W_A rfl ha
  have h_B {b : V} (hb : b ∈ B) : h b = 0 := W_B hb
  have hS {g : V → ℝ} (hg : ∀ b ∈ B, g b = 0) : ∀ x ∉ fin.toFinset, g x = 0 := fun x hx =>
    hg x (by simpa using hx)
  -- `h` is the mean over the neighbours
  have mean {x : V} (hx : x ≠ a) (hB : x ∉ B) : ∑ y ∈ nb G x, (h x - h y) = 0 := by
    have : Nontrivial V := ⟨x, a, hx⟩
    have d : (deg G x : ℝ) ≠ 0 := by exact_mod_cast (deg_pos conn x).ne'
    have e : h x = (∑ y ∈ nb G x, h y) / deg G x := W_avg (by simpa using hx) hB
    rw [eq_div_iff d] at e
    rw [Finset.sum_sub_distrib, ← e]; simp [deg, mul_comm]
  have ma : a ∈ fin.toFinset := by simpa using ha
  -- Step 3
  have value : energy G h = ∑ y ∈ nb G a, W G B {a} y := by
    rw [energy_eq, by_vertices h h _ (hS fun b => h_B), Finset.sum_eq_single_of_mem a ma, h_a,
      one_mul]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have := W_add conn disj (fin.subset (by simp)) ⟨a, Or.inl rfl⟩ y
      linarith
    · intro x hx hxa
      rw [mean hxa (by simpa using hx), mul_zero]
  refine ⟨value, fun f fa fB => ?_⟩
  -- Step 2
  let g := fun x => f x - h x
  have ga : g a = 0 := by simp [g, fa, h_a]
  have gB : ∀ b ∈ B, g b = 0 := fun b hb => by simp [g, fB b hb, h_B hb]
  have cross : ∑ᶠ e ∈ G.edgeSet, mixed h g e = 0 := by
    rw [by_vertices h g _ (hS gB)]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases hxa : x = a
    · rw [hxa, ga, zero_mul]
    · rw [mean hxa (by simpa using hx), mul_zero]
  have expand : energy G f = energy G h + 2 * (∑ᶠ e ∈ G.edgeSet, mixed h g e) + energy G g := by
    simp only [energy_eq]
    rw [by_vertices f f _ (hS fB), by_vertices h h _ (hS fun b => h_B), by_vertices h g _ (hS gB),
      by_vertices g g _ (hS gB)]
    have sym : ∑ x ∈ fin.toFinset, g x * ∑ y ∈ nb G x, (h x - h y) =
        ∑ x ∈ fin.toFinset, h x * ∑ y ∈ nb G x, (g x - g y) := by
      rw [← by_vertices h g _ (hS gB), ← by_vertices g h _ (hS fun b => h_B)]
      refine finsum_mem_congr rfl fun e _ => ?_
      induction e with | _ x y => simp only [mixed, Sym2.lift_mk]; ring
    rw [two_mul]
    nth_rw 2 [sym]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g, Finset.sum_sub_distrib]
    ring
  have := energy_nonneg G g
  rw [expand, cross]; linarith

/-- `prob.walks.escape.proof`. On a connected finite graph let `a` be a vertex and `B` a nonempty
set that does not contain `a`. For each vertex `x` let `X x` be a walk that starts at `x`. The number
of neighbours of `a` times the chance `e` that `X a` reaches `B` before a return to `a` is the least
energy of the functions `f` with `f a = 1` and `f = 0` on `B`, and it is the energy of the function
`h x`, the chance that `X x` reaches `a` before `B`. -/
theorem escape {V : Type*} [Finite V] {G : SimpleGraph V} (conn : G.Connected) {a : V} {B : Set V}
    (ha : a ∉ B) (ne : B.Nonempty) {Ω : V → Type*} [∀ x, MeasurableSpace (Ω x)]
    {P : ∀ x, Measure (Ω x)} {X : ∀ x, ℕ → Ω x → V} (walk : ∀ x, IsWalk G x (P x) (X x)) :
    let e := (P a).real {ω | ∃ n, 1 ≤ n ∧ X a n ω ∈ B ∧ ∀ i, 1 ≤ i → i ≤ n → X a i ω ≠ a}
    let h := fun x => (P x).real {ω | ∃ n, X x n ω = a ∧ ∀ i ≤ n, X x i ω ∉ B}
    IsLeast {E | ∃ f : V → ℝ, f a = 1 ∧ (∀ b ∈ B, f b = 0) ∧ energy G f = E} (deg G a * e) ∧
    h a = 1 ∧ (∀ b ∈ B, h b = 0) ∧ energy G h = deg G a * e := by
  intro e h
  obtain ⟨b, hb⟩ := ne
  have : Nontrivial V := ⟨a, b, fun h => ha (h ▸ hb)⟩
  have pos := deg_pos conn
  have eh : h = W G {a} B := funext fun x => (walk x).reach pos {a} B
  have ee : deg G a * e = ∑ y ∈ nb G a, W G B {a} y := by
    have d : (deg G a : ℝ) ≠ 0 := by exact_mod_cast (pos a).ne'
    have : e = (∑ y ∈ nb G a, W G B {a} y) / deg G a := (walk a).after pos B {a}
    rw [this, mul_div_cancel₀ _ d]
  obtain ⟨value, least⟩ := leastEnergy conn ha (Set.toFinite _)
  have h_a : h a = 1 := by rw [eh]; exact W_A rfl ha
  have h_B : ∀ b ∈ B, h b = 0 := fun b hb => by rw [eh]; exact W_B hb
  have hE : energy G h = deg G a * e := by rw [ee, ← value, eh]
  refine ⟨⟨⟨h, h_a, h_B, hE⟩, ?_⟩, h_a, h_B, hE⟩
  rintro _ ⟨f, fa, fB, rfl⟩
  rw [← hE, eh]
  exact least f fa fB

end Arche.Lessons.Next.N12Walks.Escape
