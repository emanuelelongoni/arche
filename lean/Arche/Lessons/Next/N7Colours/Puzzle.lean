import Arche.Lessons.Graphs.ChromaticPolynomial
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Colourings that are partly given

* `pathAndStar`: two trees with four vertices have the same number of colourings and different shapes.
* `puzzle`: the number of completions of a partial colouring is a monic polynomial.
* `sudoku`: a puzzle with one solution shows all colours but at most one.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N7Colours.Puzzle

open Finset
open scoped Classical
noncomputable section

/-! ## A path and a star -/

section Trees
open SimpleGraph

/-- The claim of `comb.colours.false-polynomial-knows`. `P G q` is the number of colourings of `G`
with `q` colours. -/
def Claim : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (∀ q, Graphs.ChromaticPolynomial.P G q = Graphs.ChromaticPolynomial.P H q) →
      ∃ e : V ≃ W, ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)

/-- The path with four vertices has no circle. -/
lemma path_tree : (pathGraph 4).IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨connected_pathGraph.mpr (by decide), ?_⟩
  have h : (pathGraph 4).edgeSet = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert x y
      decide
  have c : (pathGraph 4).edgeSet.ncard = 3 := by
    rw [h, show ({s(0, 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4))) =
      (({s(0, 1), s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) by simp,
      Set.ncard_coe_finset]
    decide
  rw [Nat.card_coe_set_eq, c]
  simp

/-- No vertex of the path has three different neighbours. -/
lemma path_two (v a b c : Fin 4) (ha : (pathGraph 4).Adj v a) (hb : (pathGraph 4).Adj v b)
    (hc : (pathGraph 4).Adj v c) : a = b ∨ a = c ∨ b = c := by
  rw [pathGraph_adj] at ha hb hc
  omega

/-- In a tree, a new vertex that is a neighbour of a connected set of coloured vertices has exactly
one neighbour in this set. -/
lemma one_neighbour {V : Type} {G : SimpleGraph V} (h : G.IsTree) (S : Set V)
    (hS : (G.induce S).Preconnected) (v : V) (hv : v ∉ S) (ex : ∃ a ∈ S, G.Adj v a) :
    ∃! a, a ∈ S ∧ G.Adj v a := by
  obtain ⟨a, ha, va⟩ := ex
  refine ⟨a, ⟨ha, va⟩, ?_⟩
  rintro b ⟨hb, vb⟩
  by_contra ne
  obtain ⟨p, hp⟩ := (hS ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  let q : G.Walk a b := p.map (Embedding.induce S).toHom
  have hq : q.IsPath := hp.map (Embedding.induce (G := G) S).injective
  have vq : v ∉ q.support := by
    intro m
    obtain ⟨w, _, e⟩ := List.mem_map.mp
      ((congrArg (v ∈ ·) (Walk.support_map (Embedding.induce S).toHom p)).mp m)
    have e' : w.1 = v := e
    exact hv (e' ▸ w.2)
  let r : G.Walk a b := .cons va.symm (.cons vb .nil)
  have hr : r.IsPath := by
    simp [r, Walk.cons_isPath_iff, va.ne', vb.ne, Ne.symm ne]
  have e := congrArg Subtype.val ((h.isAcyclic.subsingleton_path a b).elim ⟨q, hq⟩ ⟨r, hr⟩)
  apply vq
  rw [show q = r from e]
  simp [r]

/-- `comb.colours.false-polynomial-knows.witness`. The path and the star with four vertices are trees
and both have `q (q - 1)³` colourings (for `q = 0` both sides are `0`). In the star some vertex has
three neighbours, and in the path none has. So the claim is false. The last part is the reason: when a
tree is coloured from neighbour to neighbour, each new vertex has exactly one coloured neighbour. -/
theorem pathAndStar :
    ((pathGraph 4).IsTree ∧ (starGraph (0 : Fin 4)).IsTree) ∧
    (∀ q, Graphs.ChromaticPolynomial.P (pathGraph 4) q = q * (q - 1) ^ 3 ∧
      Graphs.ChromaticPolynomial.P (starGraph (0 : Fin 4)) q = q * (q - 1) ^ 3) ∧
    (∀ x : Fin 4, x ≠ 0 → (starGraph (0 : Fin 4)).Adj 0 x) ∧
    (∀ v a b c : Fin 4, (pathGraph 4).Adj v a → (pathGraph 4).Adj v b → (pathGraph 4).Adj v c →
      a = b ∨ a = c ∨ b = c) ∧
    ¬ Claim ∧
    (∀ (V : Type) (G : SimpleGraph V), G.IsTree → ∀ S : Set V, (G.induce S).Preconnected →
      ∀ v ∉ S, (∃ a ∈ S, G.Adj v a) → ∃! a, a ∈ S ∧ G.Adj v a) := by
  have star := isTree_starGraph (0 : Fin 4)
  have n1 (q) := (Graphs.ChromaticPolynomial.counts (pathGraph 4)).2 path_tree q
  have n2 (q) := (Graphs.ChromaticPolynomial.counts (starGraph (0 : Fin 4))).2 star q
  simp only [Fintype.card_fin, Nat.add_one_sub_one] at n1 n2
  have three (x : Fin 4) (h : x ≠ 0) : (starGraph (0 : Fin 4)).Adj 0 x :=
    starGraph_center_adj h.symm
  refine ⟨⟨path_tree, star⟩, fun q => ⟨n1 q, n2 q⟩, three, path_two, ?_,
    fun V G h S hS v hv ex => one_neighbour h S hS v hv ex⟩
  intro claim
  obtain ⟨e, he⟩ := claim _ _ (starGraph (0 : Fin 4)) (pathGraph 4) fun q => (n2 q).trans (n1 q).symm
  have := path_two (e 0) (e 1) (e 2) (e 3) ((he _ _).mp (three 1 (by decide)))
    ((he _ _).mp (three 2 (by decide))) ((he _ _).mp (three 3 (by decide)))
  simp only [e.injective.eq_iff] at this
  revert this
  decide

end Trees

/-! ## The number of completions -/

section Completions
variable {V : Type} (G : SimpleGraph V)

/-- `f` completes the colours `g` that are given on `T`. -/
def Completes {C : Type} (T : Set V) (g : T → C) (f : V → C) : Prop :=
  (∀ x y, G.Adj x y → f x ≠ f y) ∧ ∀ t : T, f t = g t

variable {D : Type} (T : Set V)

/-- Old colours for some free vertices, and a division of the others into classes. -/
abbrev Way (T : Set V) (D : Type) := Σ a : (↥Tᶜ → Option D), Setoid {v // a v = none}

variable {T}

/-- No two neighbours get the same old colour or lie in the same class. -/
def Good (g : T → D) (w : Way T D) : Prop :=
  (∀ u v : ↥Tᶜ, G.Adj u v → ∀ d, w.1 u = some d → w.1 v ≠ some d) ∧
  (∀ (u : ↥Tᶜ) (t : T), G.Adj u t → w.1 u ≠ some (g t)) ∧
  ∀ u v : {v // w.1 v = none}, G.Adj u.1 v.1 → ¬ w.2.r u v

variable {C : Type} (i : D → C)

/-- The new colours. -/
abbrev New (i : D → C) := {c : C // c ∉ Set.range i}

/-- A way, with different new colours for its classes, gives a colouring. -/
def paint (g : T → D) (w : Way T D) (j : Quotient w.2 ↪ New i) (v : V) : C :=
  if h : v ∈ T then i (g ⟨v, h⟩) else
    match e : w.1 ⟨v, h⟩ with
    | some d => i d
    | none => (j (Quotient.mk w.2 ⟨⟨v, h⟩, e⟩)).1

variable {i}

lemma paint_given (g : T → D) (w : Way T D) (j : Quotient w.2 ↪ New i) (t : T) :
    paint i g w j t = i (g t) := by simp [paint]

lemma paint_old (g : T → D) (w : Way T D) (j : Quotient w.2 ↪ New i) (v : ↥Tᶜ) (d : D)
    (h : w.1 v = some d) : paint i g w j v = i d := by
  have hv : v.1 ∉ T := v.2
  unfold paint
  rw [dite_eq_right hv]
  split
  · next d' e => rw [show d' = d from Option.some.inj (e.symm.trans h)]
  · next e => exact absurd (e.symm.trans h) (by simp)

lemma paint_new (g : T → D) (w : Way T D) (j : Quotient w.2 ↪ New i) (v : {v // w.1 v = none}) :
    paint i g w j v.1.1 = (j (Quotient.mk w.2 v)).1 := by
  have hv : v.1.1 ∉ T := v.1.2
  unfold paint
  rw [dite_eq_right hv]
  split
  · next d e => exact absurd (e.symm.trans v.2) (by simp)
  · rfl

/-- The colouring is a completion exactly if the way is good. -/
lemma paint_completes (hi : Function.Injective i) (g : T → D)
    (hg : ∀ s t : T, G.Adj s t → g s ≠ g t) (w : Way T D) (j : Quotient w.2 ↪ New i) :
    Completes G T (i ∘ g) (paint i g w j) ↔ Good G g w := by
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun u v a d hu hv => h _ _ a ?_, fun u t a hu => h _ _ a ?_, fun u v a r => h _ _ a ?_⟩
    · rw [paint_old g w j u d hu, paint_old g w j v d hv]
    · rw [paint_old g w j u _ hu, paint_given]
    · rw [paint_new, paint_new, Quotient.sound (s := w.2) r]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun t => paint_given g w j t⟩
    have mixed (u : ↥Tᶜ) (t : T) (a : G.Adj u t) : paint i g w j u ≠ paint i g w j t := by
      rw [paint_given]
      cases hu : w.1 u with
      | some d =>
        rw [paint_old g w j u d hu]
        exact fun e => h2 u t a (hu.trans (congrArg some (hi e)))
      | none =>
        rw [paint_new g w j ⟨u, hu⟩]
        exact fun e => (j _).2 ⟨_, e.symm⟩
    intro x y a
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
    · rw [paint_given g w j ⟨x, hx⟩, paint_given g w j ⟨y, hy⟩]
      exact fun e => hg ⟨x, hx⟩ ⟨y, hy⟩ a (hi e)
    · exact (mixed ⟨y, hy⟩ ⟨x, hx⟩ a.symm).symm
    · exact mixed ⟨x, hx⟩ ⟨y, hy⟩ a
    · cases ex : w.1 ⟨x, hx⟩ with
      | some d =>
        rw [paint_old g w j ⟨x, hx⟩ d ex]
        cases ey : w.1 ⟨y, hy⟩ with
        | some d' =>
          rw [paint_old g w j ⟨y, hy⟩ d' ey]
          intro e
          exact h1 ⟨x, hx⟩ ⟨y, hy⟩ a d ex (ey.trans (congrArg some (hi e).symm))
        | none =>
          rw [paint_new g w j ⟨⟨y, hy⟩, ey⟩]
          exact fun e => (j _).2 ⟨_, e⟩
      | none =>
        rw [paint_new g w j ⟨⟨x, hx⟩, ex⟩]
        cases ey : w.1 ⟨y, hy⟩ with
        | some d' =>
          rw [paint_old g w j ⟨y, hy⟩ d' ey]
          exact fun e => (j _).2 ⟨_, e.symm⟩
        | none =>
          rw [paint_new g w j ⟨⟨y, hy⟩, ey⟩]
          intro e
          exact h3 ⟨⟨x, hx⟩, ex⟩ ⟨⟨y, hy⟩, ey⟩ a (Quotient.exact (j.injective (Subtype.ext e)))

/-- Two ways with new colours that give the same colouring are equal. -/
lemma paint_injective (hi : Function.Injective i) (g : T → D) :
    Function.Injective fun p : (Σ w : Way T D, (Quotient w.2 ↪ New i)) => paint i g p.1 p.2 := by
  rintro ⟨⟨a, s⟩, j⟩ ⟨⟨b, r⟩, k⟩ h
  have h' (v : V) : paint i g ⟨a, s⟩ j v = paint i g ⟨b, r⟩ k v := congrFun h v
  obtain rfl : a = b := by
    funext v
    have := h' v
    cases ha : a v with
    | some d =>
      rw [paint_old g ⟨a, s⟩ j v d ha] at this
      cases hb : b v with
      | some d' =>
        rw [paint_old g ⟨b, r⟩ k v d' hb] at this
        rw [hi this]
      | none =>
        rw [paint_new g ⟨b, r⟩ k ⟨v, hb⟩] at this
        exact ((k _).2 ⟨_, this⟩).elim
    | none =>
      rw [paint_new g ⟨a, s⟩ j ⟨v, ha⟩] at this
      cases hb : b v with
      | some d' =>
        rw [paint_old g ⟨b, r⟩ k v d' hb] at this
        exact ((j _).2 ⟨_, this.symm⟩).elim
      | none => rfl
  have eq (v : {v // a v = none}) : j (Quotient.mk s v) = k (Quotient.mk r v) := by
    have := h' v.1.1
    rw [paint_new g ⟨a, s⟩ j v, paint_new g ⟨a, r⟩ k v] at this
    exact Subtype.ext this
  obtain rfl : s = r := by
    ext u v
    constructor <;> intro e
    · exact Quotient.exact (k.injective (by rw [← eq, ← eq, Quotient.sound e]))
    · exact Quotient.exact (j.injective (by rw [eq, eq, Quotient.sound e]))
  obtain rfl : j = k := by
    ext x
    induction x using Quotient.inductionOn with
    | _ v => exact congrArg Subtype.val (eq v)
  rfl

/-- Every completion comes from a way: some free vertices have old colours, and the others are divided
by their new colours. -/
lemma paint_surjective (g : T → D) (f : V → C) (hf : ∀ t : T, f t = i (g t)) :
    ∃ (w : Way T D) (j : Quotient w.2 ↪ New i), paint i g w j = f := by
  let a : ↥Tᶜ → Option D := fun v => if h : ∃ d, i d = f v then some h.choose else none
  have old (v d) (h : a v = some d) : f v = i d := by
    by_cases e : ∃ d, i d = f v
    · simp only [a, dite_eq_left e, Option.some.injEq] at h
      rw [← h, e.choose_spec]
    · simp [a, dite_eq_right e] at h
  have new (v) (h : a v = none) : f v ∉ Set.range i := by
    intro e
    have e' : ∃ d, i d = f v := e
    simp [a, dite_eq_left e'] at h
  let c : {v // a v = none} → New i := fun v => ⟨f v.1, new v.1 v.2⟩
  let j : Quotient (Setoid.ker c) ↪ New i := ⟨Setoid.kerLift c, Setoid.kerLift_injective c⟩
  refine ⟨⟨a, Setoid.ker c⟩, j, ?_⟩
  funext v
  by_cases hv : v ∈ T
  · rw [paint_given g _ _ ⟨v, hv⟩, ← hf]
  · cases h : a ⟨v, hv⟩ with
    | some d => rw [paint_old g ⟨a, Setoid.ker c⟩ j ⟨v, hv⟩ d h, old _ d h]
    | none => rw [paint_new g ⟨a, Setoid.ker c⟩ j ⟨⟨v, hv⟩, h⟩]; rfl

variable [Fintype V] [Fintype D]

omit [Fintype V] [Fintype D] in
lemma finite_setoid {X : Type} [Finite X] : Finite (Setoid X) :=
  Finite.of_injective (fun s : Setoid X => s.r) fun s t h => Setoid.ext fun a b => by
    rw [show s.r = t.r from h]

instance : Finite (Way T D) :=
  have (a : ↥Tᶜ → Option D) : Finite (Setoid {v // a v = none}) := finite_setoid
  inferInstance

instance : Fintype (Way T D) := Fintype.ofFinite _

/-- The number `m_j` of good ways with `j` classes. It does not depend on the number of colours. -/
def m (g : T → D) (j : ℕ) : ℕ := #{w : Way T D | Good G g w ∧ Nat.card (Quotient w.2) = j}

omit [Fintype D] in
/-- The number of classes is at most the number of free vertices. -/
lemma classes_le (w : Way T D) : Nat.card (Quotient w.2) ≤ Nat.card ↥Tᶜ :=
  (Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := w.2))).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

/-- Step 1. The number of completions. -/
lemma count [Fintype C] (hi : Function.Injective i) (g : T → D)
    (hg : ∀ s t : T, G.Adj s t → g s ≠ g t) :
    #{f : V → C | Completes G T (i ∘ g) f} =
      ∑ j ∈ range (Nat.card ↥Tᶜ + 1),
        m G g j * (Fintype.card C - Fintype.card D).descFactorial j := by
  have new : Fintype.card (New i) = Fintype.card C - Fintype.card D := by
    rw [Fintype.card_subtype_compl]
    congr 1
    exact (Fintype.card_congr (Equiv.ofInjective i hi)).symm
  have ways : #{f : V → C | Completes G T (i ∘ g) f} =
      #((univ.filter (Good G g)).sigma fun w : Way T D => (univ : Finset (Quotient w.2 ↪ New i))) := by
    symm
    apply card_bij fun p _ => paint i g p.1 p.2
    · intro p hp
      simp only [mem_sigma, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      exact (paint_completes G hi g hg _ _).mpr hp
    · exact fun p _ p' _ h => paint_injective hi g h
    · intro f hf
      have hf := (mem_filter.mp hf).2
      obtain ⟨w, j, rfl⟩ := paint_surjective g f hf.2
      refine ⟨⟨w, j⟩, ?_, rfl⟩
      simpa using (paint_completes G hi g hg _ _).mp hf
  rw [ways, card_sigma, ← sum_fiberwise_of_maps_to (g := fun w : Way T D => Nat.card (Quotient w.2))
    (t := range (Nat.card ↥Tᶜ + 1)) fun w _ => mem_range.mpr (Nat.lt_succ_of_le (classes_le w))]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter, m, card_eq_sum_ones, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have e : Fintype.card (Quotient w.2) = j := Nat.card_eq_fintype_card.symm.trans (mem_filter.mp hw).2.2
  rw [one_mul, card_univ, Fintype.card_embedding_eq, new, e]

/-- Step 2. As many classes as free vertices are possible in one way only: each free vertex is alone. -/
lemma top_one (g : T → D) : m G g (Nat.card ↥Tᶜ) = 1 := by
  let w₀ : Way T D := ⟨fun _ => none, ⊥⟩
  rw [m, card_eq_one]
  refine ⟨w₀, ?_⟩
  ext ⟨a, s⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    have c1 : Nat.card (Quotient s) ≤ Nat.card {v // a v = none} :=
      Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := s))
    have c2 : Nat.card {v // a v = none} ≤ Nat.card ↥Tᶜ :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h : Nat.card (Quotient s) = Nat.card ↥Tᶜ := h
    have b1 := (Nat.bijective_iff_injective_and_card (Subtype.val : {v // a v = none} → ↥Tᶜ)).mpr
      ⟨Subtype.val_injective, by omega⟩
    have b2 := (Nat.bijective_iff_surjective_and_card (Quotient.mk s)).mpr
      ⟨Quotient.mk_surjective, by omega⟩
    obtain rfl : a = fun _ => none := by
      funext v
      obtain ⟨u, rfl⟩ := b1.2 v
      exact u.2
    obtain rfl : s = ⊥ := by
      ext u v
      exact ⟨fun e => b2.1 (Quotient.sound e), fun e => by rw [show u = v from e]⟩
    rfl
  · intro h
    change Good G g ⟨a, s⟩ ∧ Nat.card (Quotient (⟨a, s⟩ : Way T D).2) = _
    rw [h]
    refine ⟨⟨by simp [w₀], by simp [w₀], fun u v a e => a.ne ?_⟩, ?_⟩
    · exact congrArg (fun x => x.1.1) (show u = v from e)
    · have b : Function.Bijective (Quotient.mk w₀.2) :=
        ⟨fun u v e => Quotient.exact e, Quotient.mk_surjective⟩
      change Nat.card (Quotient w₀.2) = _
      rw [← Nat.card_eq_of_bijective _ b]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)

open Polynomial

/-- The product `(q-d)(q-d-1)⋯(q-d-j+1)` as a polynomial in `q`. -/
def factor (d j : ℕ) : ℤ[X] := (descPochhammer ℤ j).comp (X - Polynomial.C (d : ℤ))

lemma factor_eval (d j q : ℕ) (h : d ≤ q) :
    (factor d j).eval (q : ℤ) = ((q - d).descFactorial j : ℕ) := by
  rw [factor, eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub h,
    descPochhammer_eval_eq_descFactorial]

lemma factor_prod (d j : ℕ) (q : ℤ) : (factor d j).eval q = ∏ k ∈ range j, (q - d - k) := by
  rw [factor, eval_comp, eval_sub, eval_X, eval_C, descPochhammer_eval_eq_prod_range]

lemma factor_monic (d j : ℕ) : (factor d j).Monic :=
  (monic_descPochhammer ℤ j).comp (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; decide)

lemma factor_degree (d j : ℕ) : (factor d j).natDegree = j := by
  rw [factor, natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

/-- `comb.colours.puzzle.proof`. The vertices in `T` have colours, given by `g`, from a set `D` with
`d` colours, and neighbours in `T` have different colours. There are numbers `m_j` such that the
polynomial `p = ∑ m_j (q-d)(q-d-1)⋯(q-d-j+1)`, with `j` from `0` to the number `n - t` of free vertices,
counts the completions for every set of `q` colours that contains the given ones. It has integer
coefficients, degree `n - t` and leading coefficient `1`. -/
theorem puzzle (g : T → D) (hg : ∀ s t : T, G.Adj s t → g s ≠ g t) :
    ∃ (m : ℕ → ℕ) (p : ℤ[X]),
      (∀ q : ℤ, p.eval q = ∑ j ∈ range (Fintype.card V - Nat.card T + 1),
        (m j : ℤ) * ∏ k ∈ range j, (q - Fintype.card D - k)) ∧
      (∀ (K : Type) [Fintype K] (i : D → K), Function.Injective i →
        (#{f : V → K | Completes G T (i ∘ g) f} : ℤ) = p.eval (Fintype.card K : ℤ)) ∧
      p.natDegree = Fintype.card V - Nat.card T ∧ p.leadingCoeff = 1 := by
  have free : Nat.card ↥Tᶜ = Fintype.card V - Nat.card T := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_eq_fintype_card]
  rw [← free]
  set N := Nat.card ↥Tᶜ
  let d := Fintype.card D
  let p : ℤ[X] := ∑ j ∈ range (N + 1), Polynomial.C (m G g j : ℤ) * factor d j
  have split : p = factor d N + ∑ j ∈ range N, Polynomial.C (m G g j : ℤ) * factor d j := by
    simp only [p]
    rw [sum_range_succ, top_one, add_comm]
    simp
  have low : (∑ j ∈ range N, Polynomial.C (m G g j : ℤ) * factor d j).degree < (factor d N).degree := by
    rw [degree_eq_natDegree (factor_monic d N).ne_zero, factor_degree]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr ?_)
    intro j hj
    refine ((degree_mul_le _ _).trans (add_le_add_left degree_C_le _)).trans_lt ?_
    rw [zero_add, degree_eq_natDegree (factor_monic d j).ne_zero, factor_degree]
    exact WithBot.coe_lt_coe.mpr (mem_range.mp hj)
  refine ⟨m G g, p, fun q => ?_, fun K _ i hi => ?_, ?_, ?_⟩
  · simp only [p, eval_finsetSum, eval_mul, eval_C, factor_prod, d]
  · have le : d ≤ Fintype.card K := Fintype.card_le_of_injective i hi
    rw [count G hi g hg]
    simp only [p, eval_finsetSum, eval_mul, eval_C, factor_eval d _ _ le, Nat.cast_sum, Nat.cast_mul]
    rfl
  · rw [split, natDegree_add_eq_left_of_degree_lt low, factor_degree]
  · rw [split, leadingCoeff_add_of_degree_lt' low]
    exact factor_monic d N

end Completions

/-! ## Two colours that nobody has seen -/

section Sudoku

/-- A cell of the Sudoku: its row and its column. -/
abbrev Cell := Fin 9 × Fin 9

/-- The block of a cell. -/
def block (x : Cell) : ℕ × ℕ := (x.1.val / 3, x.2.val / 3)

/-- No digit occurs twice in a row, in a column or in a block. -/
def Finished (s : Cell → Fin 9) : Prop :=
  (∀ r, Set.InjOn s {x | x.1 = r}) ∧ (∀ k, Set.InjOn s {x | x.2 = k}) ∧
    ∀ b, Set.InjOn s {x | block x = b}

/-- In a full square every digit occurs, since each row contains all nine. -/
lemma every_digit (s : Cell → Fin 9) (h : Finished s) (d : Fin 9) : ∃ x, s x = d := by
  have inj : Function.Injective fun k : Fin 9 => s (0, k) := fun k l e =>
    congrArg Prod.snd (h.1 0 (show (0, k) ∈ {x : Cell | x.1 = 0} from rfl)
      (show (0, l) ∈ {x : Cell | x.1 = 0} from rfl) e)
  obtain ⟨k, hk⟩ := Finite.surjective_of_injective inj d
  exact ⟨_, hk⟩

/-- If at most `q - 2` colours occur, then two different colours do not occur. -/
lemma two_missing {q : ℕ} (A : Finset (Fin q)) (h : #A + 1 < q) : ∃ x y, x ≠ y ∧ x ∉ A ∧ y ∉ A := by
  have : 1 < #Aᶜ := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp this
  exact ⟨x, y, ne, mem_compl.mp hx, mem_compl.mp hy⟩

/-- `x.comb.colours.sudoku.solution`. (a) A Sudoku with exactly one solution shows at least eight
digits. (b) If a partial colouring with at least one free vertex has exactly one completion with `q`
colours, at least `q - 1` colours are given. The last part is the remark: for each `q ≥ 1` the bound is
attained by the complete graph with `q` vertices of which all but one have different colours. -/
theorem sudoku :
    (∀ (S : Set Cell) (g : S → Fin 9),
      (∃! s : Cell → Fin 9, Finished s ∧ ∀ x : S, s x = g x) → 8 ≤ #(univ.image g)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V) (q : ℕ) (g : T → Fin q),
      1 ≤ q → (∃ v, v ∉ T) → (∃! f, Completes G T g f) → q - 1 ≤ #(univ.image g)) ∧
    (∀ (V : Type) [Fintype V] (v : V) (g : ↥({v}ᶜ : Set V) → Fin (Fintype.card V)),
      Function.Injective g → (∃! f, Completes (⊤ : SimpleGraph V) {v}ᶜ g f) ∧
        #(univ.image g) = Fintype.card V - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro S g ⟨s, ⟨fin, giv⟩, uniq⟩
    by_contra few
    obtain ⟨x, y, ne, hx, hy⟩ := two_missing (univ.image g) (by omega)
    have inj := (Equiv.swap x y).injective
    have other : Equiv.swap x y ∘ s = s := by
      apply uniq
      refine ⟨⟨fun r => inj.comp_injOn (fin.1 r), fun k => inj.comp_injOn (fin.2.1 k),
        fun b => inj.comp_injOn (fin.2.2 b)⟩, fun c => ?_⟩
      have mem : g c ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
      rw [Function.comp_apply, giv, Equiv.swap_apply_of_ne_of_ne (fun e => hx (by rw [← e]; exact mem))
        fun e => hy (by rw [← e]; exact mem)]
    obtain ⟨c, hc⟩ := every_digit s fin x
    have := congrFun other c
    rw [Function.comp_apply, hc, Equiv.swap_apply_left] at this
    exact ne this.symm
  · rintro V _ G T q g hq ⟨v, hv⟩ ⟨f, ⟨prop, giv⟩, uniq⟩
    by_contra few
    obtain ⟨x, y, ne, hx, hy⟩ := two_missing (univ.image g) (by omega)
    have mem (t) : g t ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
    by_cases occ : ∃ c, f c = x ∨ f c = y
    · have other : Equiv.swap x y ∘ f = f := by
        apply uniq
        refine ⟨fun a b h e => prop a b h ((Equiv.swap x y).injective e), fun t => ?_⟩
        rw [Function.comp_apply, giv, Equiv.swap_apply_of_ne_of_ne (fun e => hx (by rw [← e]; exact mem t))
          fun e => hy (by rw [← e]; exact mem t)]
      obtain ⟨c, hc | hc⟩ := occ <;> have := congrFun other c <;>
        rw [Function.comp_apply, hc] at this
      · rw [Equiv.swap_apply_left] at this; exact ne this.symm
      · rw [Equiv.swap_apply_right] at this; exact ne this
    · push Not at occ
      have other : Function.update f v x = f := by
        apply uniq
        refine ⟨fun a b h => ?_, fun t => ?_⟩
        · by_cases ha : a = v <;> by_cases hb : b = v
          · exact absurd (ha.trans hb.symm) h.ne
          · rw [ha, Function.update_self, Function.update_of_ne hb]; exact (occ b).1.symm
          · rw [hb, Function.update_self, Function.update_of_ne ha]; exact (occ a).1
          · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact prop a b h
        · rw [Function.update_of_ne (fun e => hv (by rw [← e]; exact t.2)), giv]
      have := congrFun other v
      rw [Function.update_self] at this
      exact (occ v).1 this.symm
  · intro V _ v g hg
    have size : #(univ.image g) = Fintype.card V - 1 := by
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_compl_set]
      simp
    refine ⟨?_, size⟩
    have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have one : #(univ.image g)ᶜ = 1 := by rw [card_compl, size, Fintype.card_fin]; omega
    obtain ⟨x, hx⟩ := card_eq_one.mp one
    have free (c) : c ∉ univ.image g ↔ c = x := by rw [← mem_compl, hx, mem_singleton]
    have hgx (t) : g t ≠ x := fun e => (free x).mpr rfl (e ▸ mem_image_of_mem _ (mem_univ _))
    refine ⟨fun a => if h : a = v then x else g ⟨a, h⟩, ⟨fun a b h => ?_, fun t => ?_⟩, ?_⟩
    · by_cases ha : a = v <;> by_cases hb : b = v
      · exact absurd (ha.trans hb.symm) h.ne
      · simp only [dite_eq_left ha, dite_eq_right hb]; exact (hgx _).symm
      · simp only [dite_eq_right ha, dite_eq_left hb]; exact hgx _
      · simp only [dite_eq_right ha, dite_eq_right hb]
        exact fun e => h.ne (congrArg Subtype.val (hg e))
    · exact dite_eq_right t.2
    · rintro f ⟨prop, giv⟩
      funext a
      by_cases ha : a = v
      · subst ha
        simp only [dite_true]
        refine (free _).mp fun m => ?_
        obtain ⟨t, -, ht⟩ := mem_image.mp m
        exact prop t a (show t.1 ≠ a from t.2) ((giv t).trans ht)
      · simp only [dite_eq_right ha]
        exact giv ⟨a, ha⟩

end Sudoku

end

end Arche.Lessons.Next.N7Colours.Puzzle
