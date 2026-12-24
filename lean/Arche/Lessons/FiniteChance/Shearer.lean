import Mathlib
import Arche.Lessons.FiniteChance.Entropy
noncomputable section
namespace Arche.Lessons.FiniteChance.Shearer
open Space Entropy Finset Real
open scoped Classical
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [LinearOrder I] [Fintype J]
  {D : I → Type} (p : Law Ω) (X : Ω → ∀ i, D i)

def proj (s : Finset I) (x : ∀ i, D i) := fun i : s => x i.val
def block (s : Finset I) := Set.rangeFactorization (fun w => proj s (X w))
local instance finBlock (s : Finset I) :
    Fintype (Set.range (fun w => proj s (X w))) := Fintype.ofFinite _

omit [Fintype I] [LinearOrder I] [Fintype Ω] in
lemma eqBlock (s : Finset I) (u v) :
    block X s u = block X s v ↔ ∀ i ∈ s, X u i = X v i := by
  simp [block, Set.rangeFactorization, Subtype.ext_iff, proj, funext_iff]

def prev (i : I) := univ.filter (· < i)
def inc (i : I) := C p (block X {i}) (block X (prev i))

lemma chain (s : Finset I) :
    (∑ i ∈ s, inc p X i) ≤ H p (block X s) ∧
    ((∀ i ∈ s, prev i ⊆ s) → (∑ i ∈ s, inc p X i) = H p (block X s)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    have h := same p (block X ∅) (fun _ => ()) (by simp [eqBlock])
    simp [h, trivialH]
  | insert i s lt ih =>
    have hi : i ∉ s := fun h => lt_irrefl _ (lt _ h)
    have sub : s ⊆ prev i := fun j h => mem_filter.mpr ⟨mem_univ _, lt j h⟩
    have e := same p (block X (insert i s)) (pair (block X {i}) (block X s))
      (by simp [pair, eqBlock])
    have b := same p (pair (block X s) (block X (prev i))) (block X (prev i)) (by
      simp only [pair, Prod.mk.injEq, eqBlock]
      exact fun _ _ => and_iff_right_of_imp fun h j hj => h j (sub hj))
    have c := same p (pair (block X {i}) (pair (block X s) (block X (prev i))))
      (pair (block X {i}) (block X (prev i))) (by
        simp only [pair, Prod.mk.injEq, eqBlock]
        exact fun _ _ => and_congr_right fun _ => and_iff_right_of_imp fun h j hj => h j (sub hj))
    have d := more p (block X {i}) (block X s) (block X (prev i))
    unfold C at d
    rw [b,c] at d
    rw [sum_insert hi, e, inc, C]
    constructor
    · linarith [ih.1]
    intro closed
    have a : prev i = s := Subset.antisymm (by
      intro j hj
      exact (mem_insert.mp (closed i (mem_insert_self _ _) hj)).resolve_left
        (mem_filter.mp hj).2.ne) sub
    have z := ih.2 fun j hj k hk => a.subset (mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hk).2.trans (lt j hj)⟩)
    rw [a, z, sub_add_cancel]

/-- prob.finite.shearer.proof (a), by counting each nonnegative increment. -/
theorem cover (S : J → Finset I) (k : ℕ)
    (hk : ∀ i, k ≤ #(univ.filter fun j => i ∈ S j)) :
    k * H p X ≤ ∑ j, H p (block X (S j)) := by
  have e := same p X (block X univ) (by simp [eqBlock, funext_iff])
  rw [e, ← (chain p X univ).2 (by simp), mul_sum]
  refine le_trans ?_ (sum_le_sum fun j _ => (chain p X (S j)).1)
  have t (j) : ∑ i ∈ S j, inc p X i = ∑ i, if i ∈ S j then inc p X i else 0 := by
    rw [← sum_filter]; simp
  simp_rw [t]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i)
    (joint p (block X {i}) (block X (prev i))).1

def dropOne (i : I) := (univ : Finset I).erase i

/-- prob.finite.shearer.proof (b), counting the ranges of the deletion maps. -/
theorem loomis (A : Finset (∀ i, D i)) (hn : 2 ≤ Fintype.card I) :
    (#A) ^ (Fintype.card I - 1) ≤
      ∏ i, Fintype.card (Set.range (fun w : A => proj (dropOne i) w.val)) := by
  rcases A.eq_empty_or_nonempty with h|h
  · rw [h, card_empty, zero_pow (by omega : Fintype.card I - 1 ≠ 0)]
    exact Nat.zero_le _
  have : Nonempty A := h.to_subtype
  let V := fun w : A => w.val
  let m i := Fintype.card (Set.range (fun w : A => proj (dropOne i) (V w)))
  let k := Fintype.card I - 1
  have count (i : I) : k ≤ #(univ.filter fun j => i ∈ dropOne j) := by
    have e : (univ.filter fun j => i ∈ dropOne j) = univ.erase i := by
      ext; simp [dropOne, ne_comm]
    simp [e, card_erase_of_mem, k]
  have low := cover (uniform A) V dropOne k count
  have full : H (uniform A) V = log (#A) / log 2 := by
    rw [same (uniform A) V (fun w => w) (by simp [V])]
    simp [H, mass, uniform, info, E]
    field_simp [h.card_pos.ne']
  have high (i : I) : H (uniform A) (block V (dropOne i)) ≤ log (m i) / log 2 := by
    have : Nonempty (Set.range (fun w : A => proj (dropOne i) (V w))) :=
      ⟨block V (dropOne i) (Classical.arbitrary A)⟩
    exact (bounds (uniform A) (block V (dropOne i))).2.1
  rw [full] at low
  have l := low.trans (sum_le_sum fun i _ => high i)
  rw [← sum_div, ← mul_div_assoc, div_le_div_iff_of_pos_right two] at l
  have mp (i) : 0 < (m i : ℝ) := by
    have : Nonempty (Set.range (fun w : A => proj (dropOne i) (V w))) :=
      ⟨block V (dropOne i) (Classical.arbitrary A)⟩
    exact_mod_cast Fintype.card_pos
  have ap : 0 < (#A : ℝ) := by exact_mod_cast h.card_pos
  have r : (#A : ℝ)^k ≤ ∏ i, (m i : ℝ) := by
    apply (log_le_log_iff (pow_pos ap _) (prod_pos fun i _ => mp i)).mp
    rw [log_pow, log_prod (fun i _ => (mp i).ne')]
    exact l
  change (#A)^k ≤ ∏ i, m i
  exact_mod_cast r
end Arche.Lessons.FiniteChance.Shearer
