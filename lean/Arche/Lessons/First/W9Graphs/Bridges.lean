import Arche.Lessons.First.W9Graphs.OpenEuler

open SimpleGraph

namespace Arche.Lessons.First.W9Graphs.Bridges
open OpenEuler

/-- The four pieces of land: the island, the banks in the north and south, the east. -/
inductive Land | I | N | S | E
  deriving DecidableEq, Fintype
open Land

variable {B : Type*}

/-- Each bridge is taken as a vertex, joined with the two pieces of land at its ends. -/
def town (f : B → Land × Land) : SimpleGraph (Land ⊕ B) where
  Adj
    | .inl a, .inr b => a = (f b).1 ∨ a = (f b).2
    | .inr b, .inl a => a = (f b).1 ∨ a = (f b).2
    | _, _ => False
  symm := ⟨by rintro (a | b) (c | d) h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

instance (f : B → Land × Land) : DecidableRel (town f).Adj
  | .inl a, .inr b => inferInstanceAs (Decidable (a = (f b).1 ∨ a = (f b).2))
  | .inr b, .inl a => inferInstanceAs (Decidable (a = (f b).1 ∨ a = (f b).2))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The seven bridges. -/
def seven : Fin 7 → Land × Land := ![(I, N), (I, N), (I, S), (I, S), (I, E), (N, E), (S, E)]

/-- One more bridge, between `a` and `b`. -/
def eight (a b : Land) : Fin 8 → Land × Land := Fin.cons (a, b) seven

/-- A walk through the town from `a` to `c` that crosses the bridges of the list in this order. -/
def Crosses (f : B → Land × Land) : Land → List B → Land → Prop
  | a, [], c => a = c
  | a, b :: l, c => ∃ d, (f b = (a, d) ∨ f b = (d, a)) ∧ Crosses f d l c

/-- A walk through the town from `a` to `c` that crosses every bridge exactly once. -/
def Tour (f : B → Land × Land) (a : Land) (l : List B) (c : Land) : Prop :=
  Crosses f a l c ∧ l.Nodup ∧ ∀ b, b ∈ l

/-- A walk through the town is a walk in the graph; bridges crossed once give edges used once. -/
lemma walk_of_crosses {f : B → Land × Land} (hf : ∀ b, (f b).1 ≠ (f b).2) {c : Land} :
    ∀ (l : List B) (a : Land), Crosses f a l c → l.Nodup →
      ∃ p : (town f).Walk (.inl a) (.inl c), p.edges.Nodup ∧
        ∀ x b, s(Sum.inl x, Sum.inr b) ∈ p.edges ↔ b ∈ l ∧ (x = (f b).1 ∨ x = (f b).2)
  | [], a, h, _ => by obtain rfl : a = c := h; exact ⟨.nil, by simp, by simp⟩
  | b :: l, a, ⟨d, hd, h⟩, nd => by
    obtain ⟨p, h1, h2⟩ := walk_of_crosses hf l d h (List.nodup_cons.mp nd).2
    have nb := (List.nodup_cons.mp nd).1
    have had : a ≠ d := by have := hf b; rcases hd with e | e <;> rw [e] at this
                           exacts [this, this.symm]
    have ha : (town f).Adj (.inl a) (.inr b) := by
      change a = _ ∨ a = _; rcases hd with e | e <;> simp [e]
    have hb : (town f).Adj (.inr b) (.inl d) := by
      change d = _ ∨ d = _; rcases hd with e | e <;> simp [e]
    refine ⟨.cons ha (.cons hb p), ?_, fun x b' => ?_⟩
    · simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by simp [had], ?_⟩, ?_, h1⟩
      · rw [h2]; exact fun h => nb h.1
      · rw [Sym2.eq_swap, h2]; exact fun h => nb h.1
    · simp only [Walk.edges_cons, List.mem_cons, h2]
      by_cases e : b' = b
      · subst e
        rcases hd with e | e <;> simp [e, nb, or_comm]
      · simp [e]

/-- A walk in the graph between pieces of land that uses no edge twice is a walk through the
town. -/
lemma crosses_of_walk [DecidableEq B] {f : B → Land × Land} {c : Land} :
    ∀ (n : ℕ) (a : Land) (p : (town f).Walk (.inl a) (.inl c)), p.length ≤ n → p.edges.Nodup →
      ∃ l, Crosses f a l c ∧ ∀ b, l.count b = p.support.count (.inr b)
  | _, _, .nil, _, _ => ⟨[], rfl, by simp⟩
  | _, _, .cons (v := .inl _) h _, _, _ => h.elim
  | _, _, .cons (v := .inr _) _ (.cons (v := .inr _) h _), _, _ => h.elim
  | 0, _, .cons (v := .inr _) _ (.cons (v := .inl _) _ _), hn, _ => by simp at hn
  | n + 1, a, .cons (v := .inr b) h (.cons (v := .inl d) h' p), hn, nd => by
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at nd
    obtain ⟨l, h1, h2⟩ := crosses_of_walk n d p (by simp at hn; omega) nd.2.2
    have had : a ≠ d := by rintro rfl; exact nd.1.1 Sym2.eq_swap
    have h : a = (f b).1 ∨ a = (f b).2 := h
    have h' : d = (f b).1 ∨ d = (f b).2 := h'
    refine ⟨b :: l, ⟨d, ?_, h1⟩, fun b' => ?_⟩
    · rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp_all
    · simp [List.count_cons, h2]

/-- An Eulerian walk of the graph between pieces of land crosses every bridge exactly once. -/
lemma tour_of_eulerian [Fintype B] [DecidableEq B] {f : B → Land × Land}
    (d2 : ∀ b, (town f).degree (.inr b) = 2) {a c : Land}
    {p : (town f).Walk (.inl a) (.inl c)} (hp : p.IsEulerian) : ∃ l, Tour f a l c := by
  obtain ⟨l, h1, h2⟩ := crosses_of_walk _ a p le_rfl hp.isTrail.edges_nodup
  have one (b) : l.count b = 1 := by
    have := visits p (.inr b)
    rw [degree_eq hp.isTrail.edges_nodup (fun e => hp.mem_edges_iff), d2] at this
    have ends0 : [Sum.inl a, Sum.inl c].count (Sum.inr b : Land ⊕ B) = 0 :=
      List.count_eq_zero.mpr (by simp)
    refine (h2 b).trans (Nat.eq_of_mul_eq_mul_left two_pos (Eq.trans ?_
      (this.symm.trans (congrArg (2 + ·) (Eq.trans ?_ ends0)))))
    all_goals congr!
  exact ⟨l, h1, List.nodup_iff_count_le_one.mpr fun b => (one b).le,
    fun b => List.count_pos_iff.mp (by rw [one]; exact one_pos)⟩

/-- The town is connected, as every piece of land has a bridge to the east. -/
lemma town_connected {f : B → Land × Land}
    (h : ∀ a, a ≠ E → ∃ b, f b = (a, E)) : (town f).Connected := by
  have land (a : Land) : (town f).Reachable (.inl E) (.inl a) := by
    by_cases ha : a = E
    · rw [ha]
    · obtain ⟨b, hb⟩ := h a ha
      have h1 : (town f).Adj (.inl E) (.inr b) := by change E = _ ∨ E = _; simp [hb]
      have h2 : (town f).Adj (.inr b) (.inl a) := by change a = _ ∨ a = _; simp [hb]
      exact h1.reachable.trans h2.reachable
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl E, ?_⟩
  rintro (a | b)
  · exact land a
  · exact (land (f b).1).trans
      (Adj.reachable (show (town f).Adj (.inl (f b).1) (.inr b) from Or.inl rfl))

lemma seven_connected : (town seven).Connected :=
  town_connected (by decide)

lemma eight_connected (a b : Land) : (town (eight a b)).Connected :=
  town_connected fun c hc => by
    obtain ⟨i, hi⟩ : ∃ i, seven i = (c, E) := by revert c; decide
    exact ⟨i.succ, hi⟩

lemma seven_odd : (Finset.univ.filter fun x => Odd ((town seven).degree x)).card = 2 * 2 := by
  decide +kernel

lemma eight_degree : ∀ a b : Land, a ≠ b →
    (∀ i, (town (eight a b)).degree (.inr i) = 2) ∧
    (∀ x, Odd ((town (eight a b)).degree (.inl x)) ↔ x ≠ a ∧ x ≠ b) := by
  decide +kernel

lemma reverse_eulerian {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsEulerian) : p.reverse.IsEulerian := fun e he => by
  rw [Walk.edges_reverse, List.count_reverse, hp e he]

/-- One more bridge: there is a walk from any of the other two pieces to the other. -/
lemma one_more {a b c d : Land} (hab : a ≠ b) (hcd : c ≠ d) (hc : c ≠ a ∧ c ≠ b)
    (hd : d ≠ a ∧ d ≠ b) :
    ∃ p : (town (eight a b)).Walk (.inl c) (.inl d), p.IsEulerian := by
  obtain ⟨d2, ho⟩ := eight_degree a b hab
  have only (x : Land ⊕ Fin 8) :
      Odd ((town (eight a b)).degree x) ↔ x = .inl c ∨ x = .inl d := by
    rcases x with x | i
    · rw [ho]
      simp only [Sum.inl.injEq]
      clear ho d2
      revert a b c d x; decide
    · simp [d2]
  have two : (Finset.univ.filter fun x => Odd ((town (eight a b)).degree x)).card = 2 := by
    rw [← Finset.card_pair (show (Sum.inl c : Land ⊕ Fin 8) ≠ .inl d by simpa using hcd)]
    congr 1
    ext x
    simp [only]
  obtain ⟨u, v, p, huv, hp⟩ := (open_euler.2.1 (eight_connected a b)).mpr two
  have h := single_ends huv hp
  rcases (only u).mp ((h u).mpr (.inl rfl)) with rfl | rfl <;>
    rcases (only v).mp ((h v).mpr (.inr rfl)) with rfl | rfl
  · exact absurd rfl huv
  · exact ⟨p, hp⟩
  · exact ⟨p.reverse, reverse_eulerian hp⟩
  · exact absurd rfl huv

/-- comb.walks.eg-bridges: the graph and its degrees; one walk is not enough and two are, with
their ends at the four pieces of land; after one more bridge between two different pieces of land
there is a walk over all bridges, from one of the other two pieces to the other. -/
theorem bridges :
    (Fintype.card (Land ⊕ Fin 7) = 11 ∧ (town seven).edgeFinset.card = 14 ∧
      (∀ b, (town seven).degree (.inr b) = 2) ∧ (town seven).degree (.inl I) = 5 ∧
      (town seven).degree (.inl N) = 3 ∧ (town seven).degree (.inl S) = 3 ∧
      (town seven).degree (.inl E) = 3) ∧
    ((¬ ∃ (u v : Land ⊕ Fin 7) (p : (town seven).Walk u v), p.IsEulerian) ∧
      (¬ ∃ a l c, Tour seven a l c) ∧
      (∃ W : List (Stroke (town seven)), Covers W ∧ W.length = 2) ∧
      ∀ W : List (Stroke (town seven)), Covers W → W.length = 2 →
        (ends W).Perm [.inl I, .inl N, .inl S, .inl E]) ∧
    ∀ a b : Land, a ≠ b →
      (∀ x, Odd ((town (eight a b)).degree (.inl x)) ↔ x ≠ a ∧ x ≠ b) ∧
      (∀ c d, c ≠ d → c ≠ a ∧ c ≠ b → d ≠ a ∧ d ≠ b →
        (∃ p : (town (eight a b)).Walk (.inl c) (.inl d), p.IsEulerian) ∧
        ∃ l, Tour (eight a b) c l d) := by
  have deg : (∀ b, (town seven).degree (.inr b) = 2) ∧ (town seven).degree (.inl I) = 5 ∧
      (town seven).degree (.inl N) = 3 ∧ (town seven).degree (.inl S) = 3 ∧
      (town seven).degree (.inl E) = 3 := by decide +kernel
  obtain ⟨two, least⟩ := open_euler.1 seven_connected 2 (by norm_num) seven_odd
  have none : ¬ ∃ (u v : Land ⊕ Fin 7) (p : (town seven).Walk u v), p.IsEulerian := by
    rintro ⟨u, v, p, hp⟩
    have := (least _ (covers_single.mpr hp)).1
    simp at this
  refine ⟨⟨by decide, ?_, deg⟩, ⟨none, ?_, two, fun W hW h => ?_⟩, fun a b hab =>
    ⟨(eight_degree a b hab).2, fun c d hcd hc hd => ?_⟩⟩
  · have h := (town seven).sum_degrees_eq_twice_card_edges
    have h' : ∑ v, (town seven).degree v = 28 := by decide +kernel
    omega
  · rintro ⟨a, l, c, h1, h2, h3⟩
    obtain ⟨p, nd, hp⟩ := walk_of_crosses (by decide) l a h1 h2
    refine none ⟨_, _, p, ((Walk.isTrail_def _).mpr nd).isEulerian_of_forall_mem fun e he => ?_⟩
    induction e using Sym2.inductionOn with | _ u v =>
    rcases u with x | b <;> rcases v with y | b'
    · exact he.elim
    · exact (hp x b').mpr ⟨h3 _, he⟩
    · rw [Sym2.eq_swap]; exact (hp y b).mpr ⟨h3 _, he⟩
    · exact he.elim
  · obtain ⟨nd, h⟩ := (least W hW).2 h
    refine (List.perm_ext_iff_of_nodup nd (by decide)).mpr fun x => ?_
    rw [h]
    revert x
    decide +kernel
  · obtain ⟨p, hp⟩ := one_more hab hcd hc hd
    exact ⟨⟨p, hp⟩, tour_of_eulerian (eight_degree a b hab).1 hp⟩

end Arche.Lessons.First.W9Graphs.Bridges
