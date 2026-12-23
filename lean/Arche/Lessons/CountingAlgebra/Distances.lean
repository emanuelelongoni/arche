import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.Distances

noncomputable section
variable {V I : Type} [Fintype V] [Fintype I]

private abbrev X (V : Type) := V → ℝ
private def q (x : X V) := x ⬝ᵥ x
private def poly (a b : ℝ) (p x : X V) := (q (x-p) - a) * (q (x-p) - b)

private lemma independent (p : I → X V) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i j, i ≠ j → q (p i - p j) = a ∨ q (p i - p j) = b) :
    LinearIndependent ℝ (fun i => poly a b (p i)) := by
  classical
  have off (i j) (ne : i ≠ j) : poly a b (p i) (p j) = 0 := by
    rcases h j i ne.symm with e|e <;> simp [poly,e]
  have diag (j) : poly a b (p j) (p j) = a*b := by simp [poly,q]
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  have e := congrFun hc (p j)
  rw [Finset.sum_apply, sum_eq_single j] at e
  · simp only [Pi.smul_apply,smul_eq_mul,diag,Pi.zero_apply] at e
    exact (mul_eq_zero.mp e).resolve_right (mul_pos ha hb).ne'
  · intro i _ ne
    simp [off i j ne]
  · simp

private abbrev Index (V : Type) := Bool ⊕ (Bool × V) ⊕ Sym2 V

private def gen : Index V → X V → ℝ
  | .inl false => fun _ => 1
  | .inl true => fun x => q x ^ 2
  | .inr (.inl (false,k)) => fun x => x k
  | .inr (.inl (true,k)) => fun x => q x * x k
  | .inr (.inr s) => fun x =>
      Sym2.lift ⟨fun i j => x i * x j, fun _ _ => mul_comm _ _⟩ s

private def W (V : Type) [Fintype V] :=
  Submodule.span ℝ (Set.range (gen (V := V)))

private lemma basic (s : Index V) : gen s ∈ W V :=
  Submodule.subset_span (Set.mem_range_self _)

private lemma quadratic (i j : V) : (fun x : X V => x i * x j) ∈ W V :=
  basic (.inr (.inr s(i,j)))

private lemma contains (a b : ℝ) (p : X V) : poly a b p ∈ W V := by
  let d (x : X V) := p ⬝ᵥ x
  have norm : q (V := V) ∈ W V := by
    have e : q (V := V) = ∑ i : V, (fun x : X V => x i * x i) := by
      funext x; rw [Finset.sum_apply]; rfl
    rw [e]
    exact Submodule.sum_mem _ fun i _ => quadratic i i
  have lin : d ∈ W V := by
    have e : d = ∑ i, p i • (fun x : X V => x i) := by
      funext x; rw [Finset.sum_apply]; rfl
    rw [e]
    exact Submodule.sum_mem _ fun i _ =>
      (W V).smul_mem (p i) (basic (.inr (.inl (false,i))))
  have cubic : (fun x => q x * d x) ∈ W V := by
    have e : (fun x => q x * d x) = ∑ i, p i • (fun x => q x * x i) := by
      funext x
      simp only [d,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun i _ =>
      (W V).smul_mem (p i) (basic (.inr (.inl (true,i))))
  have square : (fun x => d x ^ 2) ∈ W V := by
    have e : (fun x => d x ^ 2) =
        ∑ i, ∑ j, (p i * p j) • (fun x : X V => x i * x j) := by
      funext x
      simp only [d,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sq,sum_mul,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      (W V).smul_mem _ (quadratic i j)
  let u := q p - a
  let w := q p - b
  have expansion : poly a b p =
      gen (.inl true) + (-4 : ℝ) • (fun x => q x * d x) +
      (4 : ℝ) • (fun x => d x ^ 2) + (u+w) • q +
      (-2*(u+w)) • d + (u*w) • gen (.inl false) := by
    funext x
    have e : q (x-p) = q x - 2*d x + q p := by
      unfold q d
      rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm x p]
      ring
    simp only [poly,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,gen,u,w]
    ring
  rw [expansion]
  exact (W V).add_mem ((W V).add_mem ((W V).add_mem ((W V).add_mem
    ((W V).add_mem (basic (.inl true)) ((W V).smul_mem _ cubic))
    ((W V).smul_mem _ square)) ((W V).smul_mem _ norm))
    ((W V).smul_mem _ lin)) ((W V).smul_mem _ (basic (.inl false)))

/-- comb.algebraic.two-distances.proof — take the two attained distances,
square them, evaluate the isolating functions and count their generators. -/
theorem bound (_hn : 1 ≤ Fintype.card V) (p : I → V → ℝ) (hd : Function.Injective p)
    (r s : ℝ) (_ne : r ≠ s)
    (hr : ∃ i j, i ≠ j ∧ Real.sqrt ((p i - p j) ⬝ᵥ (p i - p j)) = r)
    (hs : ∃ i j, i ≠ j ∧ Real.sqrt ((p i - p j) ⬝ᵥ (p i - p j)) = s)
    (h : ∀ i j, i ≠ j → Real.sqrt ((p i - p j) ⬝ᵥ (p i - p j)) = r ∨
      Real.sqrt ((p i - p j) ⬝ᵥ (p i - p j)) = s) :
    Fintype.card I ≤ (Fintype.card V + 1) * (Fintype.card V + 4) / 2 := by
  classical
  have nn (x : X V) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)
  have pos (t : ℝ) (ht : ∃ i j, i ≠ j ∧ Real.sqrt ((p i - p j) ⬝ᵥ (p i - p j)) = t) :
      0 < t ^ 2 := by
    obtain ⟨i,j,e,rfl⟩ := ht
    rw [Real.sq_sqrt (nn _)]
    exact lt_of_le_of_ne (nn _) (Ne.symm (mt dotProduct_self_eq_zero.mp
      (sub_ne_zero.mpr (hd.ne e))))
  have li := independent p _ _ (pos r hr) (pos s hs) (by
    intro i j e
    rcases h i j e with he|he
    · left; rw [← he,Real.sq_sqrt (nn _)]; rfl
    · right; rw [← he,Real.sq_sqrt (nn _)]; rfl)
  have sub : Submodule.span ℝ (Set.range fun i => poly (r^2) (s^2) (p i)) ≤ W V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact contains _ _ _
  have dim : finrank ℝ (W V) ≤ Fintype.card (Index V) := finrank_range_le_card _
  have : Module.Finite ℝ ↥(W V) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range (gen (V := V)))
  have count := (Submodule.finrank_mono sub).trans dim
  rw [finrank_span_eq_card li] at count
  simp [Index,Sym2.card,Nat.choose_two_right] at count
  generalize Fintype.card V = n at *
  rw [show (n+1)*(n+4) = (n+1)*n + 2*(2*n+2) by ring]
  omega

end
end Arche.Lessons.CountingAlgebra.Distances
