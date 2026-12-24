import Arche.Lessons.Tilings.Schroeder
import TauCeti.Combinatorics.NonintersectingPaths.LindstromGesselViennot

/-!
# Families of Schröder paths without common vertices

This is step 2 of `comb.tilings.aztec.proof`: the numbers of the families are determinants. The
indices of the paths begin at `0`, so `src i` and `snk i` are the points `a_{i+1}`, `b_{i+1}`.
-/

namespace Arche.Lessons.Tilings.Aztec

open Schroeder Schroeder.Step

abbrev Pt := ℤ × ℤ

/-- The point that is reached from `p` by the word `u`. -/
def go (p : Pt) (u : List Step) : Pt := (p.1 + wd u, p.2 + ht u)

/-- `v` is a vertex of the path that starts at `p` and has the word `w`. -/
def On (p : Pt) (w : List Step) (v : Pt) : Prop := ∃ u t, w = u ++ t ∧ go p u = v

/-- The starting points on the left and the end points on the right. -/
def src (i : ℕ) : Pt := (-(2 * i + 1), 0)
def snk (i : ℕ) : Pt := (2 * i + 1, 0)

/-- A Schröder path of the width `2k`; if `small`, without a level step on the axis. -/
def Ok (small : Prop) (k : ℕ) (w : List Step) : Prop := IsPath k w ∧ (small → ¬ HasFlat w)

/-- The families of paths, the `i`-th one from `src i` to `snk i`, of which no two have a common
vertex. -/
def Family (small : Prop) (n : ℕ) : Set (Fin n → List Step) :=
  {π | (∀ i : Fin n, Ok small (i + i + 1) (π i)) ∧
    ∀ i j : Fin n, i ≠ j → ∀ v, On (src i) (π i) v → ¬ On (src j) (π j) v}

/-- `P n` and `S n` in the atom. -/
noncomputable def P (n : ℕ) : ℕ := (Family False n).ncard
noncomputable def S (n : ℕ) : ℕ := (Family True n).ncard

@[simp] lemma go_nil (p : Pt) : go p [] = p := by simp [go]
lemma go_cons (p : Pt) (s : Step) (u : List Step) : go p (s :: u) = go (go p [s]) u := by
  simp [go, add_assoc]
lemma go_append (p : Pt) (u v : List Step) : go p (u ++ v) = go (go p u) v := by
  simp [go, add_assoc]

lemma On.start (p : Pt) (w : List Step) : On p w p := ⟨[], w, rfl, by simp⟩
lemma On.last (p : Pt) (w : List Step) : On p w (go p w) := ⟨w, [], by simp, rfl⟩

lemma on_nil {p v : Pt} : On p [] v ↔ v = p := by
  constructor
  · rintro ⟨u, t, e, rfl⟩
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e.symm
    simp
  · rintro rfl; exact On.start _ _

lemma on_cons {p v : Pt} {s : Step} {w : List Step} :
    On p (s :: w) v ↔ v = p ∨ On (go p [s]) w v := by
  constructor
  · rintro ⟨u, t, e, rfl⟩
    cases u with
    | nil => simp
    | cons s' u =>
      obtain ⟨rfl, rfl⟩ : s = s' ∧ w = u ++ t := by simpa using e
      exact Or.inr ⟨u, t, rfl, (go_cons _ _ _).symm⟩
  · rintro (rfl | ⟨u, t, rfl, rfl⟩)
    · exact On.start _ _
    · exact ⟨s :: u, t, rfl, go_cons _ _ _⟩

lemma on_append {p v : Pt} {w w' : List Step} :
    On p (w ++ w') v ↔ On p w v ∨ On (go p w) w' v := by
  induction w generalizing p with
  | nil => simp only [List.nil_append, on_nil, go_nil]
           exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ On.start _ _) id⟩
  | cons s w ih => rw [List.cons_append, on_cons, ih, on_cons, go_cons p s w, or_assoc]

lemma wd_nonneg (w : List Step) : 0 ≤ wd w := le_trans (by positivity) (length_le w)

/-! ### Paths that cross have a common vertex -/

/-- All vertices have an odd sum of coordinates, so the difference of the heights cannot change
its sign without a common vertex: a path that is above another one stays above it, and cannot
come down to the axis at the left of the end of the other one. Always the path that is behind
makes the next step. -/
lemma stays_above : ∀ (N : ℕ) (w w' : List Step) (p p' : Pt), w.length + w'.length ≤ N →
    (p.1 + p.2) % 2 = 1 → (p'.1 + p'.2) % 2 = 1 → p.1 - p'.1 ≤ 2 → p'.1 - p.1 ≤ 2 →
    p.2 < p'.2 → (∀ u t, w = u ++ t → 0 ≤ p.2 + ht u) → p'.2 + ht w' = 0 →
    p'.1 + wd w' < p.1 + wd w → (∀ v, On p w v → ¬ On p' w' v) → False := by
  intro N
  induction N with
  | zero =>
    intro w w' p p' hN _ _ _ _ low pos e _ _
    obtain rfl : w' = [] := List.length_eq_zero_iff.1 (by omega)
    have := pos [] w rfl
    simp at this e; omega
  | succ N ih =>
    intro w w' p p' hN o o' d d' low pos e less dis
    have p0 := pos [] w rfl
    simp only [ht_nil] at p0
    have := wd_nonneg w'
    by_cases behind : p.1 ≤ p'.1
    · cases w with
      | nil => simp at less; omega
      | cons s w =>
        have ne : go p [s] ≠ p' := fun h =>
          dis p' (on_cons.2 (Or.inr (h ▸ On.start _ _))) (On.start _ _)
        have pos' : ∀ u t, w = u ++ t → 0 ≤ (go p [s]).2 + ht u := by
          rintro u t rfl
          have := pos (s :: u) t rfl
          simp only [ht_cons] at this
          simp only [go, ht_cons, ht_nil]; omega
        have dis' : ∀ v, On (go p [s]) w v → ¬ On p' w' v := fun v h =>
          dis v (on_cons.2 (Or.inr h))
        have ne' : ¬ ((go p [s]).1 = p'.1 ∧ (go p [s]).2 = p'.2) := fun h =>
          ne (Prod.ext h.1 h.2)
        simp only [List.length_cons] at hN
        rw [wd_cons] at less
        refine ih w w' (go p [s]) p' (by omega) ?_ o' ?_ ?_ ?_ pos' e ?_ dis' <;>
          revert ne' less <;> cases s <;> simp [go, dx, dy] <;> intros <;> omega
    · cases w' with
      | nil => simp at e; omega
      | cons s w' =>
        have ne : go p' [s] ≠ p := fun h =>
          dis p (On.start _ _) (on_cons.2 (Or.inr (h ▸ On.start _ _)))
        have dis' : ∀ v, On p w v → ¬ On (go p' [s]) w' v := fun v h h' =>
          dis v h (on_cons.2 (Or.inr h'))
        have ne' : ¬ ((go p' [s]).1 = p.1 ∧ (go p' [s]).2 = p.2) := fun h =>
          ne (Prod.ext h.1 h.2)
        simp only [List.length_cons] at hN
        rw [wd_cons] at less
        rw [ht_cons] at e
        refine ih w w' p (go p' [s]) (by omega) o ?_ ?_ ?_ ?_ pos ?_ ?_ dis' <;>
          revert ne' less e <;> cases s <;> simp [go, dx, dy] <;> intros <;> omega

/-- A path that starts at the left of `p` and passes over it comes above the path from `p`. -/
lemma gets_above (w : List Step) (p : Pt) (hp : p.2 = 0) (o : (p.1 + p.2) % 2 = 1)
    (pos : ∀ u t, w = u ++ t → 0 ≤ p.2 + ht u) : ∀ (w' : List Step) (p' : Pt),
    (p'.1 + p'.2) % 2 = 1 → p'.1 ≤ p.1 → (∀ u t, w' = u ++ t → 0 ≤ p'.2 + ht u) →
    p'.2 + ht w' = 0 → p.1 ≤ p'.1 + wd w' → p'.1 + wd w' < p.1 + wd w →
    (∀ v, On p w v → ¬ On p' w' v) → False := by
  intro w'
  induction w' with
  | nil =>
    intro p' _ l _ e g _ dis
    simp at e g
    refine dis p (On.start _ _) (on_nil.2 (Prod.ext ?_ ?_)) <;> omega
  | cons s w' ih =>
    intro p' o' l pos' e g less dis
    have ne : ¬ (p'.1 = p.1 ∧ p'.2 = p.2) := fun h =>
      dis p' (by rw [Prod.ext h.1 h.2]; exact On.start _ _) (On.start _ _)
    have h0 := pos' [] _ rfl
    simp only [ht_nil] at h0
    by_cases near : p.1 - 1 ≤ p'.1
    · exact stays_above _ w (s :: w') p p' le_rfl o o' (by omega) (by omega) (by omega) pos e less
        dis
    · have pos'' : ∀ u t, w' = u ++ t → 0 ≤ (go p' [s]).2 + ht u := by
        rintro u t rfl
        have := pos' (s :: u) t rfl
        simp only [ht_cons] at this
        simp only [go, ht_cons, ht_nil]; omega
      have dis' : ∀ v, On p w v → ¬ On (go p' [s]) w' v := fun v h h' =>
        dis v h (on_cons.2 (Or.inr h'))
      rw [wd_cons] at less g
      rw [ht_cons] at e
      refine ih (go p' [s]) ?_ ?_ pos'' ?_ ?_ ?_ dis' <;>
        revert less e g <;> cases s <;> simp [go, dx, dy] <;> intros <;> omega

/-- A path from `src i` to `snk j` and one from `src i'` to `snk j'` with `i < i'` and `j' < j`
have a common vertex. -/
lemma crossing {i i' j j' : ℕ} (hi : i < i') (hj : j' < j) {w w' : List Step}
    (h : IsPath (i + j + 1) w) (h' : IsPath (i' + j' + 1) w')
    (dis : ∀ v, On (src i) w v → ¬ On (src i') w' v) : False := by
  have w1 := h.width
  have w2 := h'.width
  push_cast at w1 w2
  refine gets_above w (src i) rfl (by simp [src]) ?_ w' (src i') (by simp [src])
    (by simp [src]; omega) ?_ (by simp [src, h'.height]) ?_ ?_ dis
  · intro u t e; simpa [src] using h.above u t e
  · intro u t e; simpa [src] using h'.above u t e
  · rw [w2]; simp [src]; omega
  · rw [w1, w2]; simp [src]; omega

lemma perm_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i j, i < j → σ i < σ j) : σ = 1 := by
  have m : StrictMono σ := fun i j => h i j
  have := Subsingleton.elim (m.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl (Fin n))
  ext i
  have := DFunLike.congr_fun this i
  simpa using congrArg Fin.val this

/-- If the starting points and the end points of a family without common vertices are matched by
`σ`, then `σ` is the identity. -/
lemma matched {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → List Step)
    (h : ∀ k, IsPath (σ k + k + 1) (π k))
    (dis : ∀ k l, k ≠ l → ∀ v, On (src (σ k)) (π k) v → ¬ On (src (σ l)) (π l) v) : σ = 1 := by
  refine perm_eq_one σ fun k l kl => ?_
  by_contra hn
  have : σ l < σ k := lt_of_le_of_ne (not_lt.1 hn) fun e => kl.ne' (σ.injective e)
  exact crossing (Fin.lt_def.1 this) (Fin.lt_def.1 kl) (h l) (h k) (dis l k kl.ne')

/-! ### The determinants -/

/-- The points as the vertices of a directed graph whose edges are the allowed steps. -/
@[ext] structure Net (small : Prop) where
  pt : Pt

instance net (small : Prop) : Quiver (Net small) where
  Hom p q := {s : Step // q.pt = go p.pt [s] ∧ 0 ≤ p.pt.2 ∧ 0 ≤ q.pt.2 ∧
    (small → ¬ (s = F ∧ p.pt.2 = 0))}

variable {small : Prop}

/-- The word of a path in the graph. -/
def word {p : Net small} : ∀ {q : Net small}, Quiver.Path p q → List Step
  | _, .nil => []
  | _, .cons c e => word c ++ [e.1]

lemma word_go {p q : Net small} (c : Quiver.Path p q) : q.pt = go p.pt (word c) := by
  induction c with
  | nil => simp [word]
  | cons c e ih => rw [word, go_append, ← ih]; exact e.2.1

lemma word_injective {p : Net small} : ∀ {q : Net small} (c c' : Quiver.Path p q),
    word c = word c' → c = c' := by
  intro q c
  induction c with
  | nil =>
    intro c' h
    cases c' with
    | nil => rfl
    | cons c' e => simp [word] at h
  | @cons q q' c e ih =>
    intro c' h
    cases c' with
    | nil => simp [word] at h
    | @cons r _ c' e' =>
      obtain ⟨h1, h2⟩ : word c = word c' ∧ e.1 = e'.1 := by simpa [word] using h
      obtain rfl : q = r := Net.ext (by rw [word_go c, word_go c', h1])
      rw [ih c' h1, Subtype.ext h2]

lemma vertices_word {p q : Net small} (c : Quiver.Path p q) (v : Net small) :
    v ∈ c.vertices ↔ On p.pt (word c) v.pt := by
  induction c with
  | nil => simp [word, on_nil, Net.ext_iff]
  | cons c e ih =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append, ih, word, on_append,
      ← word_go c, on_cons, on_nil, List.mem_singleton, Net.ext_iff, ← e.2.1]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inl (h ▸ (word_go c).symm ▸ On.last _ _)
      · exact Or.inr h

/-- The words that are paths in the graph. -/
def Good (small : Prop) (p : Pt) (w : List Step) : Prop :=
  (∀ u t, w = u ++ t → 0 ≤ p.2 + ht u) ∧ (small → ¬ ∃ u t, w = u ++ F :: t ∧ p.2 + ht u = 0)

lemma good_snoc {p : Pt} {w : List Step} {s : Step} : Good small p (w ++ [s]) ↔
    Good small p w ∧ 0 ≤ (go p (w ++ [s])).2 ∧ (small → ¬ (s = F ∧ (go p w).2 = 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun u t e => h1 u (t ++ [s]) (by simp [e]), ?_⟩, h1 _ [] (by simp), ?_⟩
    · rintro hs ⟨u, t, e, hu⟩
      exact h2 hs ⟨u, t ++ [s], by simp [e], hu⟩
    · rintro hs ⟨rfl, h0⟩
      exact h2 hs ⟨w, [], rfl, h0⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun u t e => ?_, ?_⟩
    · rcases List.eq_nil_or_concat t with rfl | ⟨t, x, rfl⟩
      · rw [List.append_nil] at e
        rw [← e]; exact h3
      · rw [List.concat_eq_append, ← List.append_assoc] at e
        exact h1 u t (List.append_inj' e rfl).1
    · rintro hs ⟨u, t, e, hu⟩
      rcases List.eq_nil_or_concat t with rfl | ⟨t, x, rfl⟩
      · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
        exact h4 hs ⟨by simpa using e', hu⟩
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
        exact h2 hs ⟨u, t, (List.append_inj' e rfl).1, hu⟩

lemma word_good {p q : Net small} (hp : 0 ≤ p.pt.2) (c : Quiver.Path p q) :
    Good small p.pt (word c) := by
  induction c with
  | nil =>
    refine ⟨fun u t e => ?_, ?_⟩
    · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e.symm
      simpa using hp
    · rintro - ⟨u, t, e, -⟩
      simp [word] at e
  | cons c e ih =>
    refine good_snoc.2 ⟨ih, ?_, ?_⟩
    · have := word_go (c.cons e)
      rw [word] at this
      rw [← this]; exact e.2.2.2.1
    · rw [← word_go c]; exact e.2.2.2.2

lemma good_word (p : Net small) (w : List Step) : ∀ q : Net small, q.pt = go p.pt w →
    Good small p.pt w → ∃ c : Quiver.Path p q, word c = w := by
  induction w using List.reverseRecOn with
  | nil =>
    intro q hq _
    obtain rfl : q = p := Net.ext (by simpa using hq)
    exact ⟨.nil, rfl⟩
  | append_singleton w s ih =>
    intro q hq g
    obtain ⟨g1, g2, g3⟩ := good_snoc.1 g
    obtain ⟨c, hc⟩ := ih ⟨go p.pt w⟩ rfl g1
    refine ⟨c.cons ⟨s, by rw [hq, go_append], g1.1 w [] (by simp), by rw [hq]; exact g2, g3⟩, ?_⟩
    rw [word, hc]

/-- The words from `src i` to `snk j` are the Schröder paths of the width `2 (i + j + 1)`. -/
lemma ok_iff (i j : ℕ) (w : List Step) : Ok small (i + j + 1) w ↔
    snk j = go (src i) w ∧ Good small (src i) w := by
  simp only [Ok, Good, src, snk, go, HasFlat, zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨h, f⟩
    have := h.width
    push_cast at this
    exact ⟨⟨by omega, h.height.symm⟩, h.above, f⟩
  · rintro ⟨⟨h1, h2⟩, a, f⟩
    exact ⟨⟨by push_cast; omega, h2.symm, a⟩, f⟩

lemma word_ok {i j : ℕ} (c : Quiver.Path (⟨src i⟩ : Net small) ⟨snk j⟩) :
    Ok small (i + j + 1) (word c) :=
  (ok_iff i j _).2 ⟨word_go c, word_good le_rfl c⟩

instance (i j : ℕ) : Finite (Quiver.Path (⟨src i⟩ : Net small) ⟨snk j⟩) :=
  have := (finite_paths (i + j + 1)).to_subtype
  Finite.of_injective (β := {w | IsPath (i + j + 1) w}) (fun c => ⟨word c, (word_ok c).1⟩)
    fun c c' h => word_injective c c' (congrArg Subtype.val h)

lemma card_path (i j : ℕ) : Nat.card (Quiver.Path (⟨src i⟩ : Net small) ⟨snk j⟩) =
    {w | Ok small (i + j + 1) w}.ncard := by
  refine Nat.card_eq_of_bijective (β := {w | Ok small (i + j + 1) w})
    (fun c => ⟨word c, word_ok c⟩) ⟨fun c c' h => word_injective c c' (congrArg Subtype.val h), ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨h1, h2⟩ := (ok_iff i j w).1 hw
  obtain ⟨c, hc⟩ := good_word (⟨src i⟩ : Net small) w ⟨snk j⟩ h1 h2
  exact ⟨c, Subtype.ext hc⟩

open TauCeti.Quiver in
lemma card_family (n : ℕ) :
    Nat.card {c : ∀ i : Fin n, Quiver.Path (⟨src i⟩ : Net small) ⟨snk i⟩ // IsVertexDisjoint c} =
      (Family small n).ncard := by
  have dis : ∀ c : ∀ i : Fin n, Quiver.Path (⟨src i⟩ : Net small) ⟨snk i⟩, IsVertexDisjoint c ↔
      ∀ i j : Fin n, i ≠ j → ∀ v, On (src i) (word (c i)) v → ¬ On (src j) (word (c j)) v := by
    intro c
    rw [isVertexDisjoint_iff]
    constructor
    · intro h i j ne v hv hv'
      exact h ne ((vertices_word (c i) ⟨v⟩).2 hv) ((vertices_word (c j) ⟨v⟩).2 hv')
    · intro h i j ne v hv hv'
      exact h i j ne v.pt ((vertices_word (c i) v).1 hv) ((vertices_word (c j) v).1 hv')
  refine Nat.card_eq_of_bijective (β := Family small n)
    (fun c => ⟨fun i => word (c.1 i), fun i => word_ok _, (dis _).1 c.2⟩) ⟨?_, ?_⟩
  · intro c c' h
    refine Subtype.ext (funext fun i => word_injective _ _ ?_)
    exact congrFun (congrArg Subtype.val h) i
  · rintro ⟨π, h, d⟩
    have : ∀ i : Fin n, ∃ c : Quiver.Path (⟨src i⟩ : Net small) ⟨snk i⟩, word c = π i := fun i =>
      good_word _ _ _ ((ok_iff _ _ _).1 (h i)).1 ((ok_iff _ _ _).1 (h i)).2
    choose c hc using this
    refine ⟨⟨c, (dis c).2 ?_⟩, Subtype.ext (funext hc)⟩
    intro i j; rw [hc, hc]; exact d i j

lemma sum_ones (α : Type) [Finite α] : ∑ᶠ _ : α, (1 : ℤ) = Nat.card α := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype]
  simp

lemma weight_one {p q : Net small} (c : Quiver.Path p q) :
    c.weight (fun {_ _} _ => (1 : ℤ)) = 1 := by
  induction c with
  | nil => exact Quiver.Path.weight_nil _ _
  | cons c e ih => rw [Quiver.Path.weight_cons, ih, one_mul]

open TauCeti.Quiver in
/-- Step 2. The number of the families is the determinant of the numbers of single paths. -/
theorem family_det (small : Prop) (n : ℕ) : ((Family small n).ncard : ℤ) =
    (Matrix.of fun i j : Fin n => ({w | Ok small (i + j + 1) w}.ncard : ℤ)).det := by
  have key := det_pathMatrix_eq_disjointWeight (R := ℤ) (fun {_ _} _ => 1)
    (fun i : Fin n => (⟨src i⟩ : Net small)) (fun i : Fin n => (⟨snk i⟩ : Net small)) ?_
  · rw [disjointWeight_def] at key
    simp only [weight_one, Finset.prod_const_one] at key
    rw [sum_ones, card_family] at key
    rw [← key]
    congr 1
    ext i j
    rw [pathMatrix_apply]
    simp only [weight_one, Matrix.of_apply]
    rw [sum_ones, card_path]
  · intro σ hσ c dis
    refine hσ (matched σ (fun k => word (c k)) (fun k => (word_ok (c k)).1) ?_)
    intro k l ne v hv hv'
    exact (isVertexDisjoint_iff c).1 dis ne ((vertices_word (c k) ⟨v⟩).2 hv)
      ((vertices_word (c l) ⟨v⟩).2 hv')

lemma P_det (n : ℕ) : (P n : ℤ) = (Matrix.of fun i j : Fin n => (r (i + j + 1) : ℤ)).det := by
  rw [P, family_det]
  simp [Ok, r]

lemma S_det (n : ℕ) : (S n : ℤ) = (Matrix.of fun i j : Fin n => (s (i + j + 1) : ℤ)).det := by
  rw [S, family_det]
  simp [Ok, s]

end Arche.Lessons.Tilings.Aztec
