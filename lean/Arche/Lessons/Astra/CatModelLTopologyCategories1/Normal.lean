import Arche.Lessons.SimplicialSets.Realisation
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-! Interior representatives in the quotient model of geometric realisation. -/
namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Normal
open CategoryTheory SimplexCategory Arche.Lessons.SimplicialSets.Simplices
open Arche.Lessons.SimplicialSets.Realisation
open scoped Simplicial
universe u
variable {X : SSet.{u}} {m n : ℕ}

abbrev Rep (X : SSet.{u}) := Σ c : (Σ n, X.nonDegenerate n), Simplex c.1
def Pos (t : Simplex n) := ∀ j, 0 < t.1 j

lemma hit (f : ⦋m⦌ ⟶ ⦋n⦌) (t : Simplex m) (ht : Pos t) (i : Fin (m+1)) :
    0 < (push f t).1 (f.toOrderHom i) := by
  rw [push_apply]
  apply Finset.sum_pos'
  · intro j _
    split_ifs
    exacts [t.2.1 _, le_rfl]
  · exact ⟨i, Finset.mem_univ _, by simpa using ht i⟩

lemma positive (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] (t : Simplex m) (ht : Pos t) :
    Pos (push f t) := by
  intro j
  obtain ⟨i, rfl⟩ := (epi_iff_surjective.mp (inferInstance : Epi f)) j
  exact hit f t ht i

lemma onto (f : ⦋m⦌ ⟶ ⦋n⦌) (t : Simplex m) (h : Pos (push f t)) : Epi f := by
  apply epi_iff_surjective.mpr
  intro j
  by_contra hn
  apply (h j).ne'
  rw [push_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => hn ⟨i, e⟩

/-- All positive parameterisations of a point give the same reduced pair. -/
def Stable (x : X _⦋n⦌) (t : Simplex n) (r : Rep X) : Prop :=
  ∀ {k d : ℕ} (a : ⦋k⦌ ⟶ ⦋n⦌) (s : Simplex k), Pos s → push a s = t →
    ∀ (b : ⦋k⦌ ⟶ ⦋d⦌) [Epi b] (y : X.nonDegenerate d), pull a x = pull b y.1 →
      r = ⟨⟨d,y⟩,push b s⟩

lemma reduce (x : X _⦋n⦌) (t : Simplex n) :
    ∃ r : Rep X, Stable x t r ∧ r.1.1 ≤ n ∧ Pos r.2 ∧ pt r.1.2.1 r.2 = pt x t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : Pos t
    · obtain ⟨d, b, hb, y, hy⟩ := X.exists_nonDegenerate x
      change x = pull b y.1 at hy
      refine ⟨⟨⟨d,y⟩,push b t⟩, ?_, le_of_epi b, positive b t h, ?_⟩
      · intro k l a s hs ha c hc z hz
        have : Epi a := onto a s (by rw [ha]; exact h)
        have eq : pull a x = pull (a ≫ b) y.1 := by rw [hy, pull_pull]
        have hl := X.unique_nonDegenerate_dim _ (a ≫ b) y eq c z hz
        subst l
        have hc' := X.unique_nonDegenerate_map _ (a ≫ b) y eq c z hz
        subst c
        have hz' := X.unique_nonDegenerate_simplex _ (a ≫ b) y eq _ z hz
        subst z
        rw [← ha, push_push]
      · exact (pt_pull b y.1 t).symm.trans (by rw [← hy])
    unfold Pos at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    have e := le_antisymm hj (t.2.1 j)
    cases n with
    | zero =>
      have hsum : t.1 0 = 1 := by simpa using t.2.2
      rw [show j = 0 by omega, hsum] at e
      exact False.elim (one_ne_zero e)
    | succ n =>
      obtain ⟨r, hr, hd, hp, he⟩ := ih n (Nat.lt_succ_self _) (pull (δ j) x) (drop j t e)
      refine ⟨r, ?_, Nat.le.step hd, hp, he.trans ?_⟩
      · intro k d a s hs ha b hb y hy
        have hf : factor_δ a j ≫ δ j = a := factor_δ_spec _ _ fun i hi => by
          have p := hit a s hs i
          rw [hi, ha, e] at p
          exact lt_irrefl _ p
        refine hr (factor_δ a j) s hs ?_ b y (by rw [pull_pull, hf, hy])
        apply Subtype.ext
        funext i
        rw [← push_δ_succAbove j _ i, push_push, hf, ha]
        rfl
      · rw [pt_pull, push_drop]

lemma support (t : Simplex n) :
    ∃ (k : ℕ) (a : ⦋k⦌ ⟶ ⦋n⦌) (s : Simplex k), Pos s ∧ push a s = t := by
  induction n with
  | zero =>
    refine ⟨0, 𝟙 _, t, ?_, push_id t⟩
    intro j
    have h : t.1 0 = 1 := by simpa using t.2.2
    rw [show j = 0 by omega, h]
    exact zero_lt_one
  | succ n ih =>
    by_cases h : Pos t
    · exact ⟨_, 𝟙 _, t, h, push_id t⟩
    unfold Pos at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    have e := le_antisymm hj (t.2.1 j)
    obtain ⟨k,a,s,hs,ha⟩ := ih (drop j t e)
    exact ⟨k,a ≫ δ j,s,hs,by rw [← push_push, ha, push_drop]⟩

noncomputable def norm (x : X _⦋n⦌) (t : Simplex n) := (reduce x t).choose

lemma stable (x : X _⦋n⦌) (t : Simplex n) : Stable x t (norm x t) :=
  (reduce x t).choose_spec.1

lemma compatible (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : Simplex m) :
    norm (pull f x) t = norm x (push f t) := by
  obtain ⟨k,a,s,hs,ha⟩ := support t
  obtain ⟨d,b,hb,y,hy⟩ := X.exists_nonDegenerate (pull a (pull f x))
  exact (stable _ _ a s hs ha b y hy).trans
    (stable x _ (a ≫ f) s hs (by rw [← push_push, ha]) b y (by rw [← pull_pull]; exact hy)).symm

noncomputable def normal : Space X → Rep X :=
  Quot.lift (fun p : Pieces X => norm p.1.2 p.2) (by rintro _ _ ⟨a,x,t⟩; exact compatible a x t)

lemma normal_pt (x : X.nonDegenerate n) (t : Simplex n) (ht : Pos t) :
    normal (pt x.1 t) = (⟨⟨n,x⟩, t⟩ : Rep X) := by
  exact (stable x.1 t (𝟙 _) t ht (push_id t) (𝟙 _) x rfl).trans (by rw [push_id])

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Normal
