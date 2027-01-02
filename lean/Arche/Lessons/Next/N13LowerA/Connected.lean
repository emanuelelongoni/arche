import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-! Are all towns joined? An opponent who says "no" as long as it is possible. -/

namespace Arche.Lessons.Next.N13LowerA.Connected

open SimpleGraph Classical

variable {n : ℕ}

/-- A method. At a node it asks whether there is a direct road between the different towns `a` and
`b`; it goes on with the first subtree after "no" and with the second one after "yes". At a leaf it
stops and says whether all towns are joined. -/
inductive Method (n : ℕ)
  | stop (answer : Bool)
  | ask (a b : Fin n) (hab : a ≠ b) (no yes : Method n)

/-- What the method says for the map `G`. -/
noncomputable def verdict : Method n → SimpleGraph (Fin n) → Bool
  | .stop c, _ => c
  | .ask a b _ t₀ t₁, G => if G.Adj a b then verdict t₁ G else verdict t₀ G

/-- The pairs for which the method asks if the map is `G`. -/
noncomputable def asked : Method n → SimpleGraph (Fin n) → Finset (Sym2 (Fin n))
  | .stop _, _ => ∅
  | .ask a b _ t₀ t₁, G => insert s(a, b) (if G.Adj a b then asked t₁ G else asked t₀ G)

/-- The number of the questions if the map is `G`. -/
noncomputable def questions : Method n → SimpleGraph (Fin n) → ℕ
  | .stop _, _ => 0
  | .ask a b _ t₀ t₁, G => (if G.Adj a b then questions t₁ G else questions t₀ G) + 1

theorem card_asked (t : Method n) (G : SimpleGraph (Fin n)) : (asked t G).card ≤ questions t G := by
  induction t with
  | stop c => simp [asked]
  | ask a b hab t₀ t₁ h₀ h₁ =>
    refine (Finset.card_insert_le _ _).trans ?_
    simp only [questions]
    split_ifs <;> omega

/-- The map `W` without the road between `a` and `b`. -/
def without (W : SimpleGraph (Fin n)) (a b : Fin n) : SimpleGraph (Fin n) :=
  W.deleteEdges {s(a, b)}

theorem without_adj {W : SimpleGraph (Fin n)} {a b c d : Fin n} :
    (without W a b).Adj c d ↔ W.Adj c d ∧ s(c, d) ≠ s(a, b) := by
  simp [without, deleteEdges_adj]

/-- The answers of the opponent. `Y` consists of the roads with the answer "yes", and `W` of these
roads and all pairs that have not been asked for. The answer to `{a, b}` is "no" if `W` without
`{a, b}` still joins all towns, and "yes" otherwise. The result is `(Y, W)` at the end. -/
noncomputable def play : Method n → SimpleGraph (Fin n) → SimpleGraph (Fin n) →
    SimpleGraph (Fin n) × SimpleGraph (Fin n)
  | .stop _, Y, W => (Y, W)
  | .ask a b _ t₀ t₁, Y, W =>
    if (without W a b).Connected then play t₀ Y (without W a b) else play t₁ (Y ⊔ edge a b) W

/-- What holds at each moment. The roads with the answer "yes" and the open pairs join all towns
(Step 1), and at the moment when a road got the answer "yes", a "no" would have separated some
towns. As `W` only becomes smaller, this remains true. -/
structure Moment (Y W : SimpleGraph (Fin n)) : Prop where
  le : Y ≤ W
  joined : W.Connected
  forced : ∀ c d, Y.Adj c d → ¬ (without W c d).Connected

/-- Step 1, the beginning: all pairs are open. -/
theorem start (hn : 2 ≤ n) : Moment (⊥ : SimpleGraph (Fin n)) ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨bot_le, connected_top, fun c d h => absurd h (by simp)⟩

/-- Step 1. A "no" is given only if the property is kept. -/
theorem Moment.no {Y W : SimpleGraph (Fin n)} (h : Moment Y W) {a b : Fin n}
    (hc : (without W a b).Connected) : Moment Y (without W a b) := by
  refine ⟨fun c d hcd => without_adj.2 ⟨h.le hcd, fun e => ?_⟩, hc, fun c d hcd hw => ?_⟩
  · refine h.forced c d hcd ?_
    rwa [without, e]
  · refine h.forced c d hcd (hw.mono fun u v huv => ?_)
    rw [without_adj, without_adj] at huv
    exact without_adj.2 ⟨huv.1.1, huv.2⟩

/-- A pair with the answer "yes" was still possible. -/
theorem Moment.possible {Y W : SimpleGraph (Fin n)} (h : Moment Y W) {a b : Fin n}
    (hc : ¬ (without W a b).Connected) : W.Adj a b := by
  by_contra hab
  refine hc (h.joined.mono fun u v huv => without_adj.2 ⟨huv, fun e => hab ?_⟩)
  rwa [← mem_edgeSet, ← e, mem_edgeSet]

theorem yes_adj {Y : SimpleGraph (Fin n)} {a b c d : Fin n} (hab : a ≠ b) :
    (Y ⊔ edge a b).Adj c d ↔ Y.Adj c d ∨ s(c, d) = s(a, b) := by
  rw [sup_adj, edge_adj, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact .inl h
    · right; tauto
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨by tauto, hab⟩
    · exact .inr ⟨by tauto, hab.symm⟩

/-- Step 1. A "yes" does not change the set of the possible roads. -/
theorem Moment.yes {Y W : SimpleGraph (Fin n)} (h : Moment Y W) {a b : Fin n} (hab : a ≠ b)
    (hc : ¬ (without W a b).Connected) : Moment (Y ⊔ edge a b) W := by
  refine ⟨fun c d hcd => ?_, h.joined, fun c d hcd => ?_⟩
  · rcases (yes_adj hab).1 hcd with h' | e
    · exact h.le h'
    · rw [← mem_edgeSet, e, mem_edgeSet]; exact h.possible hc
  · rcases (yes_adj hab).1 hcd with h' | e
    · exact h.forced c d h'
    · rwa [without, e]

/-- Step 1. What holds at the beginning holds at the end. -/
theorem step1 (t : Method n) : ∀ {Y W : SimpleGraph (Fin n)}, Moment Y W →
    Moment (play t Y W).1 (play t Y W).2 := by
  induction t with
  | stop c => exact fun h => h
  | ask a b hab t₀ t₁ h₀ h₁ =>
    intro Y W h
    by_cases hc : (without W a b).Connected
    · simp only [play, hc, ite_true]; exact h₀ (h.no hc)
    · simp only [play, hc, ite_false]; exact h₁ (h.yes hab hc)

/-- Step 2. As long as the pair `{a, b}` is open, the roads with the answer "yes" alone do not join
all towns. -/
theorem step2 {Y W : SimpleGraph (Fin n)} (h : Moment Y W) {a b : Fin n} (hW : W.Adj a b)
    (hY : ¬ Y.Adj a b) : ¬ Y.Connected := by
  intro hc
  -- a way of roads with the answer "yes" leads from `a` to `b`; take the first road on it
  obtain ⟨p, hp⟩ := hc.exists_isPath a b
  cases p with
  | nil => exact hW.ne rfl
  | @cons _ d _ had q =>
    rw [Walk.cons_isPath_iff] at hp
    refine h.forced a d had ?_
    -- one can go from `d` to `b` along the rest of the way, and then to `a`
    have hq : ∀ e ∈ q.edges, e ∈ (without W a d).edgeSet := by
      intro e he
      induction e with | _ u v => ?_
      refine without_adj.2 ⟨h.le (q.adj_of_mem_edges he), fun e' => hp.2 ?_⟩
      rw [e'] at he
      exact q.fst_mem_support_of_mem_edges he
    have hab : (without W a d).Adj a b := without_adj.2 ⟨hW, fun e => hY (by
      rw [← mem_edgeSet, e, mem_edgeSet]; exact had)⟩
    have hr : (without W a d).Reachable a d := hab.reachable.trans (q.transfer _ hq).reachable.symm
    -- so without the road `{a, d}` no towns are separated
    have := h.joined.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := h.joined.preconnected u v
    induction w with
    | nil => exact Reachable.refl _
    | @cons u x v hux _ ih =>
      refine Reachable.trans ?_ ih
      by_cases e : s(u, x) = s(a, d)
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr
        · exact hr.symm
      · exact (without_adj.2 ⟨hux, e⟩).reachable

/-- The set of possible roads becomes smaller, and the set of the roads with "yes" larger. -/
theorem play_mono (t : Method n) : ∀ Y W : SimpleGraph (Fin n),
    Y ≤ (play t Y W).1 ∧ (play t Y W).2 ≤ W := by
  induction t with
  | stop c => exact fun Y W => ⟨le_rfl, le_rfl⟩
  | ask a b hab t₀ t₁ h₀ h₁ =>
    intro Y W
    by_cases hc : (without W a b).Connected
    · simp only [play, hc, ite_true]
      exact ⟨(h₀ _ _).1, (h₀ _ _).2.trans fun u v h => (without_adj.1 h).1⟩
    · simp only [play, hc, ite_false]
      exact ⟨le_sup_left.trans (h₁ _ _).1, (h₁ _ _).2⟩

/-- Step 3. All maps that contain the roads with "yes" and only possible roads agree with all
answers: the method asks the same questions and says the same. -/
theorem same (t : Method n) : ∀ {Y W : SimpleGraph (Fin n)}, Moment Y W →
    ∃ (S : Finset (Sym2 (Fin n))) (c : Bool),
      (∀ G, (play t Y W).1 ≤ G → G ≤ (play t Y W).2 → asked t G = S ∧ verdict t G = c) ∧
      ∀ u v, u ≠ v → s(u, v) ∉ S →
        (W.Adj u v → (play t Y W).2.Adj u v) ∧ ((play t Y W).1.Adj u v → Y.Adj u v) := by
  induction t with
  | stop c => exact fun _ => ⟨∅, c, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨id, id⟩⟩
  | ask a b hab t₀ t₁ h₀ h₁ =>
    intro Y W h
    by_cases hc : (without W a b).Connected
    · obtain ⟨S, c, hG, hS⟩ := h₀ (h.no hc)
      simp only [play, hc, ite_true]
      refine ⟨insert s(a, b) S, c, fun G h1 h2 => ?_, fun u v huv hu => ?_⟩
      · have : ¬ G.Adj a b := fun hab' =>
          (without_adj.1 ((play_mono t₀ _ _).2 (h2 hab'))).2 rfl
        simp only [asked, verdict, this, ite_false, hG G h1 h2, and_self]
      · rw [Finset.mem_insert, not_or] at hu
        exact ⟨fun hW => (hS u v huv hu.2).1 (without_adj.2 ⟨hW, hu.1⟩), (hS u v huv hu.2).2⟩
    · obtain ⟨S, c, hG, hS⟩ := h₁ (h.yes hab hc)
      simp only [play, hc, ite_false]
      refine ⟨insert s(a, b) S, c, fun G h1 h2 => ?_, fun u v huv hu => ?_⟩
      · have : G.Adj a b := h1 ((play_mono t₁ _ _).1 ((yes_adj hab).2 (.inr rfl)))
        simp only [asked, verdict, this, ite_true, hG G h1 h2, and_self]
      · rw [Finset.mem_insert, not_or] at hu
        exact ⟨(hS u v huv hu.2).1, fun h' =>
          ((yes_adj hab).1 ((hS u v huv hu.2).2 h')).resolve_right hu.1⟩

/-- `x.logic.lower-bounds.connected.solution`. There are `n ≥ 2` towns. A method that says for every
map whether all towns are joined asks for some map for all pairs of towns, and these are
`n (n - 1) / 2` questions. -/
theorem connected (n : ℕ) (hn : 2 ≤ n) (t : Method n)
    (ht : ∀ G : SimpleGraph (Fin n), verdict t G = true ↔ G.Connected) :
    ∃ G : SimpleGraph (Fin n), (∀ a b : Fin n, a ≠ b → s(a, b) ∈ asked t G) ∧
      n * (n - 1) / 2 ≤ questions t G := by
  have h := step1 t (start hn)
  obtain ⟨S, c, hG, hS⟩ := same t (start hn)
  have all : ∀ a b : Fin n, a ≠ b → s(a, b) ∈ S := by
    intro a b hab
    by_contra hu
    have h1 := hS a b hab hu
    -- if all open pairs are roads, all towns are joined; if none of them is, they are not
    have hyes := (ht _).2 h.joined
    have hno := mt (ht _).1 (step2 h (h1.1 (by simpa using hab)) fun h' => by simpa using h1.2 h')
    rw [(hG _ h.le le_rfl).2] at hyes
    rw [(hG _ le_rfl h.le).2] at hno
    exact hno hyes
  refine ⟨_, fun a b hab => (hG _ h.le le_rfl).1 ▸ all a b hab, ?_⟩
  refine le_trans ?_ (card_asked t _)
  rw [(hG _ h.le le_rfl).1]
  have hc := card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [Fintype.card_fin, Nat.choose_two_right] at hc
  rw [← hc]
  refine Finset.card_le_card fun e he => ?_
  induction e with | _ a b => ?_
  exact all a b (by simpa using he)

end Arche.Lessons.Next.N13LowerA.Connected
