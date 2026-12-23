import Arche.Lessons.Quivers.Graphs

/-! Three paths with a common end inside a graph. They are used in `ring.quivers.dynkin.proof`,
step 2, where they are made as long as possible. -/

namespace Arche.Lessons.Quivers.Paths

open Finset Graphs

variable {I A : Type} {Γ : Quiv I A}

/-- Three paths in `Γ` with a common beginning `v k 0` and no other common vertex. The path `k` has
the vertices `v k 0, …, v k (n k)`. -/
structure Emb (Γ : Quiv I A) (n : Fin 3 → ℕ) (v : Fin 3 → ℕ → I) : Prop where
  center : ∀ k k', v k 0 = v k' 0
  ne : ∀ k t, t < n k → ∀ k', v k (t + 1) ≠ v k' 0
  inj : ∀ k t k' t', t < n k → t' < n k' → v k (t + 1) = v k' (t' + 1) → k = k' ∧ t = t'
  edge : ∀ k t, t < n k → ∃ a, Joins Γ a (v k t) (v k (t + 1))

/-- `i` lies on one of the paths. -/
def On (n : Fin 3 → ℕ) (v : Fin 3 → ℕ → I) (i : I) : Prop := ∃ k t, t ≤ n k ∧ v k t = i

namespace Emb

variable {n : Fin 3 → ℕ} {v : Fin 3 → ℕ → I}

/-- The vertices of the paths. -/
def φ (n : Fin 3 → ℕ) (v : Fin 3 → ℕ → I) : Option (Arm n) → I
  | none => v 0 0
  | some a => v a.1 (a.2 + 1)

lemma φ_inj (h : Emb Γ n v) : Function.Injective (φ n v) := by
  rintro (_ | ⟨k, t⟩) (_ | ⟨k', t'⟩) e
  · rfl
  · exact absurd e.symm (h.ne _ _ t'.2 _)
  · exact absurd e (h.ne _ _ t.2 _)
  · obtain ⟨rfl, h2⟩ := h.inj _ _ _ _ t.2 t'.2 e
    obtain rfl := Fin.ext h2
    rfl

lemma φ_tgt (h : Emb Γ n v) (k : Fin 3) (t : Fin (n k)) : φ n v ((starG n).tgt ⟨k, t⟩) = v k t := by
  obtain ⟨_ | t, ht⟩ := t
  · exact h.center _ _
  · rfl

lemma on_iff (h : Emb Γ n v) (i : I) : On n v i ↔ ∃ x, φ n v x = i := by
  constructor
  · rintro ⟨k, _ | t, ht, rfl⟩
    · exact ⟨none, h.center _ _⟩
    · exact ⟨some ⟨k, ⟨t, ht⟩⟩, rfl⟩
  · rintro ⟨_ | ⟨k, t⟩, rfl⟩
    · exact ⟨0, 0, Nat.zero_le _, rfl⟩
    · exact ⟨k, t + 1, t.2, rfl⟩

/-- The edges of the paths are different. -/
lemma exists_edges (h : Emb Γ n v) : ∃ η : Arm n → A, Function.Injective η ∧
    ∀ a, Joins Γ (η a) (φ n v ((starG n).src a)) (φ n v ((starG n).tgt a)) := by
  choose η hη using fun a : Arm n => h.edge a.1 a.2 a.2.2
  have h1 a : Joins Γ (η a) (φ n v (some a)) (φ n v ((starG n).tgt a)) := by
    obtain ⟨k, t⟩ := a
    rw [h.φ_tgt]
    exact (hη _).symm
  refine ⟨η, fun a b e => ?_, h1⟩
  have ha := h1 a
  have hb := h1 b
  rw [e] at ha
  have key : (some a = some b) ∨ (some a = (starG n).tgt b ∧ (starG n).tgt a = some b) := by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl (h.φ_inj (h1.symm.trans h3))
    · exact .inr ⟨h.φ_inj (h1.symm.trans h3), h.φ_inj (h2.symm.trans h4)⟩
    · exact .inr ⟨h.φ_inj (h2.symm.trans h4), h.φ_inj (h1.symm.trans h3)⟩
    · exact .inl (h.φ_inj (h2.symm.trans h4))
  rcases key with e | ⟨e1, e2⟩
  · exact Option.some.inj e
  · -- the distance from the common vertex would grow in both directions
    exfalso
    have dist {a b : Arm n} (e : some a = (starG n).tgt b) : (a.2 : ℕ) < b.2 := by
      unfold starG at e
      dsimp only at e
      split_ifs at e with h0
      cases Option.some.inj e
      change (b.2 : ℕ) - 1 < b.2
      omega
    have := dist e1
    have := dist e2.symm
    omega

/-- One more vertex at the end of one of the paths. -/
lemma extend (h : Emb Γ n v) {k₀ : Fin 3} {w : I} (hw : ¬ On n v w) {a : A}
    (ha : Joins Γ a (v k₀ (n k₀)) w) :
    ∃ v', Emb Γ (Function.update n k₀ (n k₀ + 1)) v' := by
  classical
  have hw' : ∀ k t, t ≤ n k → v k t ≠ w := fun k t ht e => hw ⟨k, t, ht, e⟩
  let v' (k : Fin 3) (t : ℕ) : I := if k = k₀ ∧ t = n k₀ + 1 then w else v k t
  have old {k : Fin 3} {t : ℕ} (ht : t ≤ n k) : v' k t = v k t := by
    refine ite_eq_right fun h => ?_
    obtain ⟨rfl, rfl⟩ := h; omega
  have new : v' k₀ (n k₀ + 1) = w := ite_eq_left ⟨rfl, rfl⟩
  have cases {k : Fin 3} {t : ℕ} (ht : t < Function.update n k₀ (n k₀ + 1) k) :
      t < n k ∨ (k = k₀ ∧ t = n k₀) := by
    by_cases hk : k = k₀
    · subst hk; rw [Function.update_self] at ht; omega
    · rw [Function.update_of_ne hk] at ht; exact .inl ht
  refine ⟨v', fun k k' => ?_, fun k t ht k' => ?_, fun k t k' t' ht ht' e => ?_, fun k t ht => ?_⟩
  · rw [old (Nat.zero_le _), old (Nat.zero_le _)]; exact h.center _ _
  · rw [old (Nat.zero_le _)]
    rcases cases ht with ht | ⟨rfl, rfl⟩
    · rw [old ht]; exact h.ne k t ht k'
    · rw [new]; exact (hw' _ _ (Nat.zero_le _)).symm
  · rcases cases ht with h1 | ⟨rfl, rfl⟩ <;> rcases cases ht' with h2 | ⟨rfl, rfl⟩
    · rw [old h1, old h2] at e; exact h.inj _ _ _ _ h1 h2 e
    · rw [old h1, new] at e; exact absurd e (hw' _ _ h1)
    · rw [old h2, new] at e; exact absurd e.symm (hw' _ _ h2)
    · exact ⟨rfl, rfl⟩
  · rcases cases ht with ht | ⟨rfl, rfl⟩
    · rw [old ht, old ht.le]; exact h.edge k t ht
    · rw [old le_rfl, new]; exact ⟨a, ha⟩

/-- A path has no vertex twice. -/
lemma line_inj (h : Emb Γ n v) {k : Fin 3} {t t' : ℕ} (ht : t ≤ n k) (ht' : t' ≤ n k)
    (e : v k t = v k t') : t = t' := by
  rcases t with _ | t <;> rcases t' with _ | t'
  · rfl
  · exact absurd e.symm (h.ne _ _ ht' _)
  · exact absurd e (h.ne _ _ ht _)
  · rw [(h.inj _ _ _ _ ht ht' e).2]

end Emb

end Arche.Lessons.Quivers.Paths
