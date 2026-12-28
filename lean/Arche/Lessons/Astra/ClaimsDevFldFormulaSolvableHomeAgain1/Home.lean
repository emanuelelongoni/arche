import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Permutations

/-! Any three roots, from any nonsingular point of the formula disc.
A short path inside the disc to a point outside the countable exceptional
set also handles starting points which belong to that set. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Home

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Permutations (Fibre four loop transport)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Rerouting (detour)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines (good smaller)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Paths (trans backward)
open Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (L cyc)
open Set Filter

variable {x y : ℂ} {D E : Set ℂ} {n : ℕ} {l : List (ℂ → ℂ)}

lemma collective (hd : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (h : ∀ f ∈ l, Line D n f) :
    ∃ E : Set ℂ, E.Countable ∧ (B 5)ᶜ ⊆ E ∧
      ∀ f ∈ l, AnalyticOnNhd ℂ f D ∧ Returns D E n f := by
  induction l with
  | nil => exact ⟨_, four, Subset.rfl, by simp⟩
  | cons g l ih =>
    obtain ⟨hg, S, hs, _, rg⟩ := good hd cv ne (h g (by simp))
    obtain ⟨E, he, be, hl⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨S ∪ E, hs.union he, be.trans subset_union_right, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨hg, fun x hx p hp c => rg x hx p hp (smaller c subset_union_left)⟩
    · exact ⟨(hl f hf).1, fun x hx p hp c =>
        (hl f hf).2 x hx p hp (smaller c subset_union_right)⟩

open Classical in
lemma carry (e : Fibre x ≃ Fibre y) (a b c i : Fibre x) :
    e (cyc a b c i) = cyc (e a) (e b) (e c) (e i) := by
  have swap (a b i : Fibre x) :
      e (Equiv.swap a b i) = Equiv.swap (e a) (e b) (e i) := by
    by_cases h : i = a
    · rw [h, Equiv.swap_apply_left, Equiv.swap_apply_left]
    by_cases g : i = b
    · rw [g, Equiv.swap_apply_right, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne h g,
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne h) (e.injective.ne g)]
  simp only [cyc, Equiv.Perm.mul_apply, swap]

open Classical in
lemma cycleAt (hd : IsOpen D) (cv : Convex ℝ D) (h : ∀ f ∈ l, Line D n f)
    (hx : x ∈ D) (bx : x ∈ B 5) (a b c : Fibre x) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ γ : Path x x, (∀ s, γ s ∈ B 5) ∧ (∀ f ∈ l, Follows γ f f) ∧
      ∀ i : Fibre x, Moves 5 γ i (cyc a b c i) := by
  obtain ⟨E, he, be, r⟩ := collective hd cv ⟨x,hx⟩ h
  obtain ⟨y, hy, ny⟩ := (he.dense_compl ℝ).inter_open_nonempty D hd ⟨x,hx⟩
  have disjointB {t : ℂ} (ht : t ∉ E) : t ∈ B 5 := by
    by_contra ht'
    exact ht (be ht')
  obtain ⟨q, cq, dq⟩ := detour four hd cv hx hy (notMem_compl_iff.mpr bx)
    (notMem_compl_iff.mpr (disjointB ny))
  have bq : ∀ s, q s ∈ B 5 := fun s => notMem_compl_iff.mp (cq s)
  have br : ∀ s, q.symm s ∈ B 5 := fun _ => bq _
  obtain ⟨e, heq⟩ := transport bq
  obtain ⟨p, lp, cp, hp⟩ := loop he (disjointB ny) ny n (e a) (e b) (e c)
    (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne bc)
  have bp : ∀ s, p s ∈ B 5 := fun s => disjointB (cp s)
  refine ⟨(q.trans p).trans q.symm, trans_mem (trans_mem bq bp) br, fun f hf => ?_, fun i => ?_⟩
  · have w : Follows q f f :=
      ⟨fun _ => f, ⟨fun s => (r f hf).1 _ (dq s), fun _ => Eventually.of_forall fun _ => .rfl⟩,
        .rfl, .rfl⟩
    exact trans (trans w ((r f hf).2 y hy p lp cp)) (backward w)
  · have m := hp (e i)
    rw [← carry] at m
    exact moves_trans id (moves_trans id (heq i) m) (moves_symm id (heq _))

open Classical in
/-- The order on the left is first κ, then λ, then the inverses of κ and λ in order.
The second clause concerns a whole finite list, at any common depth bound n.
A three-cycle fixes every root outside its three named entries. -/
theorem home :
    (∀ a b c d e : Fin 5, [a,b,c,d,e].Nodup →
      (cyc a e b)⁻¹ * ((cyc a d c)⁻¹ * (cyc a e b * cyc a d c)) = cyc a b c) ∧
    ∀ (D : Set ℂ), IsOpen D → Convex ℝ D → D.Nonempty →
    ∀ (n : ℕ) (l : List (ℂ → ℂ)), (∀ f ∈ l, Line D n f) →
      (∃ x ∈ D, Nat.card (Fibre x) = 5) ∧
      ∀ x ∈ D, Nat.card (Fibre x) = 5 →
      ∀ a b c : Fibre x, a ≠ b → a ≠ c → b ≠ c →
        ∃ γ : Path x x, (∀ s, γ s ∈ B 5) ∧ (∀ f ∈ l, Follows γ f f) ∧
          ∀ i : Fibre x, Moves 5 γ i (cyc a b c i) := by
  refine ⟨fun _ _ _ _ _ => chronological, fun D hd cv ne n l h => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, bx⟩ := (four.dense_compl ℝ).inter_open_nonempty D hd ne
    exact ⟨x, hx, (ncard_iff (by decide : 2 ≤ 5)).mpr (notMem_compl_iff.mp bx)⟩
  · exact fun _ hx card => cycleAt hd cv h hx ((ncard_iff (by decide : 2 ≤ 5)).mp card)

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Home
