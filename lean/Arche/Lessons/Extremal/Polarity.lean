import Arche.Lessons.Extremal.Kovari
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions
open SimpleGraph Finset Projectivization Module
open scoped LinearAlgebra.Projectivization Matrix
namespace Arche.Lessons.Extremal.Polarity
open scoped Classical

section Lines
variable {F : Type*} [Field F]

/-- The lines through `0` in a subspace `W` are the lines of the whole space that lie in `W`. -/
lemma linesIn {V : Type*} [AddCommGroup V] [Module F V] (W : Submodule F V) :
    Nat.card {w : ℙ F V // w.submodule ≤ W} = Nat.card (ℙ F W) := by
  have inj := map_injective (τ := RingHom.id F) W.subtype W.subtype_injective
  rw [← Nat.card_range_of_injective inj]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
  induction w with | h w hw =>
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem]
  constructor
  · intro h
    exact ⟨mk F ⟨w, h⟩ (fun e => hw (congrArg Subtype.val e)), rfl⟩
  · rintro ⟨u, hu⟩
    induction u with | h u hu0 =>
    rw [map_mk, mk_eq_mk_iff'] at hu
    obtain ⟨a, ha⟩ := hu
    have m : a • w ∈ W := by rw [ha]; exact u.2
    have a0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hu0 (Subtype.ext ha.symm)
    exact (W.smul_mem_iff a0).mp m

/-- Independent equations: `k` of them in three unknowns leave a space of dimension `3 - k`. -/
lemma solutions {k : ℕ} (M : Matrix (Fin k) (Fin 3) F) (ind : LinearIndependent F M.row) :
    finrank F (LinearMap.ker M.mulVecLin) + k = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have r : finrank F (LinearMap.range M.mulVecLin) = k := by
    have := M.finrank_span_range_row
    rw [finrank_span_eq_card ind, Fintype.card_fin, ← Matrix.finrank_range_mulVecLin] at this
    exact this.symm
  rw [r, finrank_fin_fun] at h
  omega

lemma orthogonal_iff {k : ℕ} (M : Matrix (Fin k) (Fin 3) F) (w : ℙ F (Fin 3 → F)) :
    w.submodule ≤ LinearMap.ker M.mulVecLin ↔ ∀ i (h : M i ≠ 0), (mk F (M i) h).orthogonal w := by
  induction w with | h w hw =>
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    funext_iff]
  refine forall_congr' fun i => ⟨fun h _ => h, fun h => ?_⟩
  by_cases z : M i = 0
  · change M i ⬝ᵥ w = 0
    rw [z, zero_dotProduct]
  · exact h z

/-- The lines orthogonal to one line form a plane, with `q + 1` lines. -/
lemma plane [Finite F] (v : ℙ F (Fin 3 → F)) :
    Nat.card {w : ℙ F (Fin 3 → F) // v.orthogonal w} = Nat.card F + 1 := by
  induction v with | h a ha =>
  let M : Matrix (Fin 1) (Fin 3) F := Matrix.of fun _ => a
  have dim := solutions M (LinearIndependent.of_subsingleton (0 : Fin 1) ha)
  rw [← card_of_finrank_two F _ (by omega : finrank F (LinearMap.ker M.mulVecLin) = 2), ← linesIn]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun w => ?_)
  rw [orthogonal_iff]
  exact ⟨fun h _ _ => h, fun h => h 0 ha⟩

/-- At most one line is orthogonal to two different lines. -/
lemma oneCommon [Finite F] {v v' : ℙ F (Fin 3 → F)} (ne : v ≠ v') {w w' : ℙ F (Fin 3 → F)}
    (h : v.orthogonal w) (h' : v'.orthogonal w) (k : v.orthogonal w') (k' : v'.orthogonal w') :
    w = w' := by
  induction v with | h a ha =>
  induction v' with | h b hb =>
  let M : Matrix (Fin 2) (Fin 3) F := Matrix.of ![a, b]
  have ind : LinearIndependent F M.row := by
    refine (LinearIndependent.pair_iff' ha).mpr fun c hc => ne ?_
    exact ((mk_eq_mk_iff' F b a hb ha).mpr ⟨c, hc⟩).symm
  have dim := solutions M ind
  have one := card_of_finrank F (LinearMap.ker M.mulVecLin) (n := 1) (by omega)
  rw [← linesIn, sum_range_one, pow_zero, Nat.card_eq_one_iff_unique] at one
  have mem (u : ℙ F (Fin 3 → F)) (h : (mk F a ha).orthogonal u) (h' : (mk F b hb).orthogonal u) :
      u.submodule ≤ LinearMap.ker M.mulVecLin := by
    rw [orthogonal_iff]
    intro i
    fin_cases i
    · exact fun _ => h
    · exact fun _ => h'
  exact congrArg Subtype.val (one.1.elim ⟨w, mem w h h'⟩ ⟨w', mem w' k k'⟩)
end Lines

variable (p : ℕ) [Fact p.Prime]

/-- The lines through `0` in the space of dimension three over the field with `p` elements. -/
abbrev Line := ℙ (ZMod p) (Fin 3 → ZMod p)

noncomputable instance : Fintype (Line p) := Fintype.ofFinite _

/-- Join two different lines if they are orthogonal. -/
def polarity : SimpleGraph (Line p) where
  Adj v w := v ≠ w ∧ v.orthogonal w
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma vertices : Fintype.card (Line p) = p ^ 2 + p + 1 := by
  rw [← Nat.card_eq_fintype_card, card_of_finrank (ZMod p) _ (n := 3) (by simp), Nat.card_zmod]
  simp [sum_range_succ]
  ring

/-- One of the `p + 1` orthogonal lines may be the line itself. -/
lemma degrees (v : Line p) :
    (polarity p).degree v = if v.orthogonal v then p else p + 1 := by
  have all : #{w : Line p | v.orthogonal w} = p + 1 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, plane, Nat.card_zmod]
  have e : (polarity p).neighborFinset v = (univ.filter fun w : Line p => v.orthogonal w).erase v := by
    ext w
    rw [mem_neighborFinset, mem_erase, mem_filter_univ]
    exact and_congr_left' ne_comm
  rw [← card_neighborFinset_eq_degree, e, card_erase_eq_ite, all]
  simp

lemma common {v w : Line p} (ne : v ≠ w) :
    #{u | (polarity p).Adj v u ∧ (polarity p).Adj w u} ≤ 1 := by
  refine card_le_one.mpr fun u hu u' hu' => ?_
  obtain ⟨a, b⟩ := (mem_filter.mp hu).2
  obtain ⟨a', b'⟩ := (mem_filter.mp hu').2
  exact oneCommon ne a.2 b.2 a'.2 b'.2

/-- A graph in which two vertices have at most one common neighbour has no cycle of length `4`. -/
lemma noFour (v : Line p) (c : (polarity p).Walk v v) (hc : c.IsCycle) : c.length ≠ 4 := by
  intro len
  match c, hc, len with
  | .cons (v := a) h₁ (.cons (v := b) h₂ (.cons (v := d) h₃ (.cons h₄ .nil))), hc, _ =>
    have nd := hc.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_or] at nd
    have := card_le_one.mp (common p (v := v) (w := b) (Ne.symm nd.2.1.2.1)) a
      (by simp [h₁, h₂.symm]) d (by simp [h₄.symm, h₃])
    exact nd.1.2.1 this

/-- comb.extremal.eg-polarity. -/
theorem polarityGraph :
    Fintype.card (Line p) = p ^ 2 + p + 1 ∧
    (∀ v, (polarity p).degree v = p ∨ (polarity p).degree v = p + 1) ∧
    (∀ v w, v ≠ w → #{u | (polarity p).Adj v u ∧ (polarity p).Adj w u} ≤ 1) ∧
    (∀ v (c : (polarity p).Walk v v), c.IsCycle → c.length ≠ 4) ∧
    (p * Fintype.card (Line p) / 2 : ℝ) ≤ #(polarity p).edgeFinset ∧
    1 / 2 * ((Fintype.card (Line p) : ℝ) ^ (3 / 2 : ℝ) - Fintype.card (Line p)) ≤
      #(polarity p).edgeFinset ∧
    #(polarity p).edgeFinset ≤
      1 / 2 * ((Fintype.card (Line p) : ℝ) ^ (3 / 2 : ℝ) + Fintype.card (Line p)) ∧
    |#(polarity p).edgeFinset - 1 / 2 * (Fintype.card (Line p) : ℝ) ^ (3 / 2 : ℝ)| ≤
      1 / p * (1 / 2 * (Fintype.card (Line p) : ℝ) ^ (3 / 2 : ℝ)) := by
  have deg (v) : (polarity p).degree v = p ∨ (polarity p).degree v = p + 1 := by
    rw [degrees]; split <;> simp
  have low : (p * Fintype.card (Line p) / 2 : ℝ) ≤ #(polarity p).edgeFinset := by
    have h : ∑ _v : Line p, p ≤ ∑ v, (polarity p).degree v :=
      sum_le_sum fun v _ => by rcases deg v with h | h <;> omega
    rw [sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul] at h
    have : (Fintype.card (Line p) * p : ℝ) ≤ 2 * #(polarity p).edgeFinset := by exact_mod_cast h
    linarith
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have nv : (Fintype.card (Line p) : ℝ) = p ^ 2 + p + 1 := by exact_mod_cast vertices p
  have ne : Nonempty (Line p) := Fintype.card_pos_iff.mp (by rw [vertices]; omega)
  -- The upper bound is the theorem with `s = t = 2`.
  have up := Kovari.kovari (polarity p) 2 2 (by norm_num) (by norm_num) fun T hT => by
    obtain ⟨v, w, ne, rfl⟩ := card_eq_two.mp hT
    refine Nat.lt_succ_of_le ((card_le_card ?_).trans (common p ne))
    intro u hu
    simpa using hu
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (Line p) := ⟨_, rfl⟩
  rw [← hn] at low up nv ⊢
  have n0 : 0 < n := by rw [nv]; positivity
  have pow : n ^ (3 / 2 : ℝ) = n * √n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add n0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have ex : (2 : ℝ) - 1 / (2 : ℕ) = 3 / 2 := by norm_num
  have one : (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
  rw [ex, one, Real.one_rpow, one_mul, one_mul] at up
  -- As `p ^ 2 ≤ n ≤ (p + 1) ^ 2`, the root of `n` lies between `p` and `p + 1`.
  have root : √n ≤ p + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by rw [nv]; nlinarith⟩
  have root' : (p : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by rw [nv]; nlinarith)
  have lower : 1 / 2 * (n ^ (3 / 2 : ℝ) - n) ≤ #(polarity p).edgeFinset := by
    refine le_trans ?_ low
    rw [pow]
    nlinarith [mul_le_mul_of_nonneg_left root n0.le]
  refine ⟨vertices p, deg, fun v w ne => common p ne, noFour p, low, lower, up, ?_⟩
  have small : n ≤ 1 / p * n ^ (3 / 2 : ℝ) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ p0, pow]
    exact mul_le_mul_of_nonneg_left root' n0.le
  rw [abs_le]
  constructor <;> linarith
end Arche.Lessons.Extremal.Polarity
