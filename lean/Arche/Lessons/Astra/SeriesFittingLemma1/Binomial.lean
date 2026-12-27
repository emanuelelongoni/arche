import Arche.Lessons.Astra.SeriesFittingLemma1.Sums

namespace Arche.Lessons.Astra.SeriesFittingLemma1.Binomial

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy
open Arche.Lessons.Astra.SeriesFittingLemma1.Sums
variable {G : Type*} [Group G] {a b f g s : G →* G}

lemma commute (e : Adds a b (MonoidHom.id G)) : Function.Commute a b := by
  intro x
  apply mul_left_cancel (a := a (a x))
  calc
    a (a x) * a (b x) = a (a x * b x) := (map_mul a _ _).symm
    _ = a x := congrArg a (e x).symm
    _ = a (a x) * b (a x) := e _

/-- Ordered product over the binary tree of words. A prefix containing i and j
letters of the two sorts has been collected using commutation. -/
def tree (a b : G →* G) (x : G) : ℕ → ℕ → ℕ → G
  | 0,i,j => a^[i] (b^[j] x)
  | m+1,i,j => tree a b x m (i+1) j * tree a b x m i (j+1)

lemma expandTree (e : Adds a b (MonoidHom.id G)) (x : G) (m i j : ℕ) :
    tree a b x m i j = a^[i] (b^[j] x) := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    rw [tree,ih,ih,Function.iterate_succ_apply',Function.iterate_succ_apply' b,
      (commute e).iterate_left i (b^[j] x)]
    exact (e _).symm

lemma killed {a : G →* G} {r i : ℕ} (hr : ∀ x, a^[r] x = 1) (hi : r ≤ i) (x : G) :
    a^[i] x = 1 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Function.iterate_add_apply,hr]

lemma vanish {r t : ℕ} (hr : ∀ x, a^[r] x = 1) (ht : ∀ x, b^[t] x = 1)
    (x : G) (m i j : ℕ) (h : r+t ≤ m+i+j+1) : tree a b x m i j = 1 := by
  induction m generalizing i j with
  | zero =>
    rw [tree]
    by_cases hi : r ≤ i
    · exact killed hr hi _
    rw [killed ht (by omega : t ≤ j)]
    exact Function.iterate_fixed (map_one a) _
  | succ m ih => rw [tree,ih _ _ (by omega),ih _ _ (by omega),one_mul]

theorem certificate (hG : Indecomposable G) (hi : MaxOn G fun H => H.Normal)
    (hd : MinOn G fun H => H.Normal) (hf : NormalEnd f) (hg : NormalEnd g) (e : Adds f g s) :
    (NilpotentEnd f → NilpotentEnd g → NilpotentEnd s) ∧
    (Function.Bijective s → Function.Bijective f ∨ Function.Bijective g) := by
  have := hG.1
  have bad (nf : NilpotentEnd f) (ng : NilpotentEnd g) (hs : Function.Bijective s) : False := by
    obtain ⟨a,b,ab,⟨r,_,hr⟩,⟨t,_,ht⟩⟩ := reduce hG hi hd hf hg e nf ng hs
    obtain ⟨x,hx⟩ := exists_ne (1 : G)
    exact hx ((expandTree ab x (r+t-1) 0 0).symm.trans (vanish hr ht x _ _ _ (by omega)))
  refine ⟨fun nf ng => (dichotomy hG hi hd _ (normal_sum hf hg e)).1.or.resolve_right
    (bad nf ng), fun hb => ?_⟩
  by_contra! h
  exact bad ((dichotomy hG hi hd _ hf).1.or.resolve_right h.1)
    ((dichotomy hG hi hd _ hg).1.or.resolve_right h.2) hb

end Arche.Lessons.Astra.SeriesFittingLemma1.Binomial
