import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rerouting

/-! First transport a permutation to a new base point. Then avoid the
exceptional set. Finally take commutators as many times as necessary. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Permutations

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rerouting (reroute)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths (clear_comm)
open Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (L comm cyc two_more)
open Set

noncomputable section

abbrev Fibre (x : ℂ) := {z : ℂ // (fam 5 x).IsRoot z}

variable {E : Set ℂ} {x y : ℂ}

lemma four : (B 5)ᶜ.Countable :=
  (finite_of_ncard_ne_zero (by rw [card_compl (by decide : 2 ≤ 5)]; decide)).countable

lemma transport {p : Path x y} (hp : ∀ s, p s ∈ B 5) :
    ∃ e : Fibre x ≃ Fibre y, ∀ i, Moves 5 p (i : Fibre x) (e i) := by
  have hq : ∀ s, p.symm s ∈ B 5 := fun s => hp _
  have fwd (i : Fibre x) : ∃ j : Fibre y, Moves 5 p i j := by
    obtain ⟨z, hz, e⟩ := moves_exists (by decide) hp i.2
    exact ⟨⟨z,e⟩, hz⟩
  have rev (j : Fibre y) : ∃ i : Fibre x, Moves 5 p.symm j i := by
    obtain ⟨z, hz, e⟩ := moves_exists (by decide) hq j.2
    exact ⟨⟨z,e⟩, hz⟩
  choose f hf using fwd
  choose g hg using rev
  have l (i) : g (f i) = i := Subtype.ext (moves_unique (by decide) hq (hg _) (moves_symm id (hf i)))
  have r (j) : f (g j) = j := by
    have m : Moves 5 p.symm.symm (g j) j := moves_symm id (α := p.symm) (hg j)
    rw [Path.symm_symm] at m
    exact Subtype.ext (moves_unique (by decide) hp (hf _) m)
  exact ⟨⟨f, g, l, r⟩, hf⟩

lemma all (hx : x ∈ B 5) (σ : Equiv.Perm (Fibre x)) :
    ∃ p : Path x x, (∀ s, p s ∈ B 5) ∧ ∀ i : Fibre x, Moves 5 p i (σ i) := by
  have hb : IsPathConnected (B 5) := by
    simpa using four.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨q, hq⟩ := hb.joinedIn x hx 0 (origin (by decide : 2 ≤ 5)).2
  obtain ⟨e, he⟩ := transport hq
  let τ : Equiv.Perm (Rts 5) := (e.symm.trans σ).trans e
  obtain ⟨l, hl⟩ := permutation (by decide : 2 ≤ 5) τ
  let p : Path (0 : ℂ) 0 := l.map continuous_subtypeVal
  have hp : ∀ s, p s ∈ B 5 := fun s => (l s).2
  have hq' : ∀ s, q.symm s ∈ B 5 := fun s => hq _
  refine ⟨(q.trans p).trans q.symm, trans_mem (trans_mem hq hp) hq', fun i => ?_⟩
  have hm : Moves 5 p (e i) (e (σ i)) := by
    have h : Moves 5 p (e i) (τ (e i)) := hl (e i)
    simpa [τ] using h
  exact moves_trans id (moves_trans id (he i) hm) (moves_symm id (he _))

lemma base (he : E.Countable) (hx : x ∈ B 5) (nx : x ∉ E) (σ : Equiv.Perm (Fibre x)) :
    ∃ p : Path x x, Clear E p ∧ ∀ i : Fibre x, Moves 5 p i (σ i) := by
  have card : Nat.card (Fibre x) = 5 := (ncard_iff (by decide)).mpr hx
  have : Finite (Fibre x) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨p, hp, h⟩ := all hx σ
  unfold Moves at h
  choose u h0 h1 hu using h
  obtain ⟨q, cq, hq⟩ := reroute he p.continuous hp p.source p.target nx nx (u := u) hu
  exact ⟨q, cq, fun i => by simpa only [h0, h1] using hq i⟩


lemma commActs {p q : Path x x} {σ τ : Equiv.Perm (Fibre x)}
    (hp : ∀ i : Fibre x, Moves 5 p i (σ i)) (hq : ∀ i : Fibre x, Moves 5 q i (τ i))
    (i : Fibre x) : Moves 5 (comm p q) i ((τ⁻¹ * (σ⁻¹ * (τ * σ))) i) := by
  have inv {p : Path x x} {σ : Equiv.Perm (Fibre x)} (h : ∀ i : Fibre x, Moves 5 p i (σ i))
      (j : Fibre x) : Moves 5 p.symm j (σ⁻¹ j) := by
    have hh : Moves 5 p.symm (σ (σ⁻¹ j)) (σ⁻¹ j) := moves_symm id (h _)
    simpa using hh
  exact moves_trans id (moves_trans id (moves_trans id (hp i) (hq _)) (inv hp _)) (inv hq _)

open Classical in
theorem loop (he : E.Countable) (hx : x ∈ B 5) (nx : x ∉ E) (n : ℕ) :
    ∀ a b c : Fibre x, a ≠ b → a ≠ c → b ≠ c →
      ∃ p ∈ L x n, Clear E p ∧ ∀ i : Fibre x, Moves 5 p i (cyc a b c i) := by
  induction n with
  | zero =>
    intro a b c _ _ _
    obtain ⟨p, cp, hp⟩ := base he hx nx (cyc a b c)
    exact ⟨p, mem_univ _, cp, hp⟩
  | succ n ih =>
    intro a b c ab ac bc
    have card : Nat.card (Fibre x) = 5 := (ncard_iff (by decide)).mpr hx
    have : Finite (Fibre x) := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨d, e, da, db, dc, ea, eb, ec, ed⟩ := two_more card.ge a b c
    obtain ⟨p, lp, cp, hp⟩ := ih a d c da.symm ac dc
    obtain ⟨q, lq, cq, hq⟩ := ih a e b ea.symm ab eb
    refine ⟨comm p q, ⟨p, lp, q, lq, rfl⟩, clear_comm.mpr ⟨cp,cq⟩, fun i => ?_⟩
    rw [← chronological (show [a,b,c,d,e].Nodup from by
      simp [ab, ac, bc, da.symm, db.symm, dc.symm, ea.symm, eb.symm, ec.symm, ed.symm])]
    exact commActs hp hq i

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Permutations
