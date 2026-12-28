import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Flow

-- E indexes edges with one chosen direction per edge. T indexes oriented
-- triangles. L e and R e are precisely the two faces incident to e.
variable {E T : Type} [DecidableEq E] [DecidableEq T] (L R : E → T)

def unit (e : E) (s : ℤ) : E → ℤ := fun d => if d = e then s else 0

inductive Walk : T → T → (E → ℤ) → Prop
  | nil (x : T) : Walk x x 0
  | left (e : E) {y w} : Walk (L e) y w → Walk (R e) y (unit e 1 + w)
  | right (e : E) {y w} : Walk (R e) y w → Walk (L e) y (unit e (-1) + w)

inductive Rivers : (E → ℤ) → Prop
  | empty : Rivers 0
  | cons {x u v} : Walk L R x x u → Rivers v → Rivers (u+v)

variable [Fintype E]

def δ (x y : T) : ℤ := if x = y then 1 else 0

-- Evaluation on the boundary of t, oriented with t on the left.
def boundary (w : E → ℤ) (t : T) := ∑ e, w e * (δ (L e) t - δ (R e) t)

omit [DecidableEq E] in
lemma add (v w : E → ℤ) (t : T) :
    boundary L R (v+w) t = boundary L R v t + boundary L R w t := by
  simp [boundary, add_mul, Finset.sum_add_distrib]

lemma single (e : E) (s : ℤ) (t : T) :
    boundary L R (unit e s) t = s * (δ (L e) t - δ (R e) t) := by
  simp [boundary,unit,ite_mul]

lemma ends {x y : T} {w : E → ℤ} (h : Walk L R x y w) (t : T) :
    boundary L R w t = δ y t - δ x t := by
  induction h with
  | nil => simp [boundary]
  | left _ _ ih | right _ _ ih => rw [add,single,ih]; ring

theorem closed {x : T} {w : E → ℤ} (h : Walk L R x x w) (t : T) :
    boundary L R w t = 0 := by rw [ends L R h,sub_self]

def mass (w : E → ℤ) := ∑ e, (w e).natAbs

lemma less (w : E → ℤ) (e : E) (s : ℤ)
    (hs : (w e - s).natAbs < (w e).natAbs) :
    mass (w - unit e s) < mass w := by
  apply Finset.sum_lt_sum
  · intro d _
    by_cases h : d = e
    · subst d; simpa [unit] using hs.le
    · simp [unit,h]
  · exact ⟨e, Finset.mem_univ _, by simpa [unit] using hs⟩

-- Extract a path towards the missing endpoint, or start a fresh loop
-- when the remaining table has zero boundary.
lemma decompose (n : ℕ) (w : E → ℤ) (hw : mass w = n) :
    (∀ x y : T, x ≠ y → (∀ t, boundary L R w t = δ y t - δ x t) →
      ∃ u v, Walk L R x y u ∧ Rivers L R v ∧ w = u+v) ∧
    ((∀ t, boundary L R w t = 0) → Rivers L R w) := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have rest (e : E) (s : ℤ) (hs : (w e - s).natAbs < (w e).natAbs)
        (x y : T) (hb : ∀ t, boundary L R w t = δ y t - δ x t + s*(δ (L e) t - δ (R e) t)) :
        ∃ u v, Walk L R x y u ∧ Rivers L R v ∧ w = (unit e s + u)+v := by
      let z := w - unit e s
      have eq : w = unit e s + z := by unfold z; abel
      have b (t : T) : boundary L R z t = δ y t - δ x t := by
        have a := hb t
        rw [eq,add,single] at a
        linarith
      have recu := ih (mass z) ((less w e s hs).trans_eq hw) z rfl
      by_cases h : x = y
      · subst y
        exact ⟨0,z,.nil _,recu.2 (by simpa using b),by rw [add_zero,← eq]⟩
      obtain ⟨u,v,p,q,d⟩ := recu.1 x y h b
      exact ⟨u,v,p,q,by rw [eq,d,add_assoc]⟩
    constructor
    · intro x y h b
      have neg : boundary L R w x < 0 := by rw [b]; simp [δ,h.symm]
      obtain ⟨e,he⟩ : ∃ e, w e * (δ (L e) x - δ (R e) x) < 0 := by
        by_contra! bad
        exact neg.not_ge (Finset.sum_nonneg fun e _ => bad e)
      unfold δ at he
      split_ifs at he with a c <;> norm_num at he
      · subst x
        obtain ⟨u,v,p,q,d⟩ := rest e (-1) (by omega) (R e) y (by intro t; rw [b]; ring)
        exact ⟨_,_,.right e p,q,d⟩
      · subst x
        obtain ⟨u,v,p,q,d⟩ := rest e 1 (by omega) (L e) y (by intro t; rw [b]; ring)
        exact ⟨_,_,.left e p,q,d⟩
    · intro b
      by_cases h : w = 0
      · subst w; exact .empty
      obtain ⟨e,he⟩ := Function.ne_iff.mp h
      change w e ≠ 0 at he
      rcases lt_or_gt_of_ne he with lt|gt
      · obtain ⟨u,v,p,q,d⟩ := rest e (-1) (by omega) (R e) (L e) (by intro t; rw [b]; ring)
        rw [d]; exact .cons (.right e p) q
      · obtain ⟨u,v,p,q,d⟩ := rest e 1 (by omega) (L e) (R e) (by intro t; rw [b]; ring)
        rw [d]; exact .cons (.left e p) q

theorem certificate (w : E → ℤ) (h : ∀ t, boundary L R w t = 0) :
    Rivers L R w := (decompose L R _ w rfl).2 h
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Flow
