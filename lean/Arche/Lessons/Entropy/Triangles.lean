import Mathlib
import Arche.Lessons.FiniteChance.Shearer

noncomputable section
namespace Arche.Lessons.Entropy.Triangles
open Finset Real
open Arche.Lessons.FiniteChance.Shearer
open scoped Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The triples of vertices that form a triangle, with the order of the vertices. -/
def triples : Finset (Fin 3 → V) :=
  univ.filter fun x => ∀ j k, j ≠ k → G.Adj (x j) (x k)

lemma injective {x : Fin 3 → V} (h : x ∈ triples G) : Function.Injective x := by
  intro j k e
  by_contra n
  exact ((mem_filter.mp h).2 j k n).ne e

/-- Every triangle has six orders of its vertices. -/
lemma orders (s : Finset V) (hs : s ∈ G.cliqueFinset 3) :
    #((triples G).filter fun x => univ.image x = s) = 6 := by
  obtain ⟨cl, c⟩ := SimpleGraph.mem_cliqueFinset_iff.mp hs
  have six : #(univ : Finset (Fin 3 ↪ s)) = 6 := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, c, Fintype.card_fin]
    rfl
  rw [← six]
  symm
  refine card_bij (fun e _ i => (e i).val) ?_ ?_ ?_
  · intro e _
    have inj : Function.Injective fun i => (e i).val :=
      Subtype.val_injective.comp e.injective
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun j k n => ?_⟩, ?_⟩
    · exact cl (e j).2 (e k).2 (inj.ne n)
    · apply eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        exact (e i).2
      · rw [card_image_of_injective _ inj, c]
        simp
  · intro e _ f _ h
    ext i
    exact congrFun h i
  · intro x hx
    obtain ⟨hx, im⟩ := mem_filter.mp hx
    refine ⟨⟨fun i => ⟨x i, im ▸ mem_image_of_mem x (mem_univ i)⟩, fun i j h => ?_⟩,
      mem_univ _, rfl⟩
    exact injective G hx (congrArg Subtype.val h)

/-- The set of the triples has `6t` elements. -/
lemma six : #(triples G) = 6 * #(G.cliqueFinset 3) := by
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin 3 → V => univ.image x)
    (t := G.cliqueFinset 3), sum_congr rfl (orders G), sum_const, smul_eq_mul, mul_comm]
  intro x hx
  refine mem_coe.mpr (SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩)
  · intro u hu v hv n
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hx).2 i j fun e => n (congrArg x e)
  · rw [card_image_of_injective _ (injective G hx)]
    simp

/-- Without one coordinate there remain pairs of neighbours, at most `2m`. -/
lemma shadow (i : Fin 3)
    (F : Fintype (Set.range fun w : triples G => proj (D := fun _ => V) (dropOne i) w.val)) :
    Fintype.card (Set.range fun w : triples G => proj (D := fun _ => V) (dropOne i) w.val) ≤
      2 * #G.edgeFinset := by
  obtain ⟨j, k, n, hj, hk, all⟩ :
      ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ ∀ l, l ≠ i → l = j ∨ l = k :=
    (by decide : ∀ i : Fin 3, ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ ∀ l, l ≠ i → l = j ∨ l = k) i
  have mj : j ∈ dropOne i := mem_erase.mpr ⟨hj, mem_univ _⟩
  have mk : k ∈ dropOne i := mem_erase.mpr ⟨hk, mem_univ _⟩
  rw [← G.dart_card_eq_twice_card_edges]
  have adj (y : Set.range fun w : triples G => proj (D := fun _ => V) (dropOne i) w.val) :
      G.Adj (y.val ⟨j, mj⟩) (y.val ⟨k, mk⟩) := by
    obtain ⟨_, w, rfl⟩ := y
    exact (mem_filter.mp w.2).2 j k n
  refine Fintype.card_le_of_injective (fun y => (⟨(_, _), adj y⟩ : G.Dart)) ?_
  intro y z h
  have h' := congrArg SimpleGraph.Dart.toProd h
  obtain ⟨a, b⟩ := Prod.mk.inj h'
  apply Subtype.ext
  funext ⟨l, hl⟩
  rcases all l (mem_erase.mp hl).1 with rfl | rfl
  · exact a
  · exact b

/-- The inequality of Loomis and Whitney for the ordered triangles. -/
lemma counted : (6 * #(G.cliqueFinset 3)) ^ 2 ≤ (2 * #G.edgeFinset) ^ 3 := by
  have l := loomis (triples G) (by simp)
  have card : Fintype.card (Fin 3) - 1 = 2 := rfl
  rw [six, card, Fin.prod_univ_three] at l
  have a := shadow G 0 (finBlock _ _)
  have b := shadow G 1 (finBlock _ _)
  have c := shadow G 2 (finBlock _ _)
  have u := Nat.mul_le_mul (Nat.mul_le_mul a b) c
  have v := l.trans u
  rwa [← pow_two, ← pow_succ] at v

/-- x.prob.entropy.triangles.solution: Loomis and Whitney for the ordered triangles. -/
theorem bound : (#(G.cliqueFinset 3) : ℝ) ≤ √2 / 3 * (#G.edgeFinset : ℝ) ^ (3 / 2 : ℝ) := by
  set t := #(G.cliqueFinset 3)
  set m := #G.edgeFinset
  have lw : (6 * t) ^ 2 ≤ (2 * m) ^ 3 := counted G
  have r : (6 * t : ℝ) ^ 2 ≤ (2 * m) ^ 3 := by exact_mod_cast lw
  have e : (m : ℝ) ^ (3 / 2 : ℝ) = m * √m := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add_of_nonneg (by positivity)
      (by norm_num) (by norm_num), rpow_one, sqrt_eq_rpow]
  rw [e]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, div_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
  nlinarith
end Arche.Lessons.Entropy.Triangles
