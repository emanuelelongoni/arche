import Mathlib.Tactic
import Mathlib.Algebra.Lie.Classical
import Arche.Lessons.LieRepresentations.Maps

/-! The algebra sl₃(ℂ): the six matrices h₁, h₂, e₁, e₂, f₁, f₂, their brackets, and step 4 of
ring.lie-representations.highest.proof: there is no solvable ideal except 0. -/
namespace Arche.Lessons.LieRepresentations.Sl3
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev L := SpecialLinear.sl (Fin 3) ℂ

lemma val_smul (c : ℂ) (x : L) : (c • x).val = c • x.val := rfl
lemma val_add (x y : L) : (x+y).val = x.val+y.val := rfl
lemma val_zero : (0 : L).val = 0 := rfl

/-- E_ij for i ≠ j. -/
def E (i j : Fin 3) (ne : i ≠ j) : L := SpecialLinear.single i j ne 1
lemma E_val (i j ne) : (E i j ne).val = Matrix.single i j 1 := rfl

def h₁ : L := ⟨Matrix.single 0 0 1 - Matrix.single 1 1 1, by
  simp [SpecialLinear.sl]⟩
def h₂ : L := ⟨Matrix.single 1 1 1 - Matrix.single 2 2 1, by
  simp [SpecialLinear.sl]⟩
def e₁ : L := E 0 1 (by decide)
def e₂ : L := E 1 2 (by decide)
def f₁ : L := E 1 0 (by decide)
def f₂ : L := E 2 1 (by decide)

lemma h₁_val : h₁.val = !![1,0,0;0,-1,0;0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h₁]
lemma h₂_val : h₂.val = !![0,0,0;0,1,0;0,0,-1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h₂]
lemma e₁_val : e₁.val = !![0,1,0;0,0,0;0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁,E_val]
lemma e₂_val : e₂.val = !![0,0,0;0,0,1;0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₂,E_val]
lemma f₁_val : f₁.val = !![0,0,0;1,0,0;0,0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [f₁,E_val]
lemma f₂_val : f₂.val = !![0,0,0;0,0,0;0,1,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [f₂,E_val]

macro "brackets" : tactic => `(tactic| (
  apply Subtype.ext
  simp only [SpecialLinear.sl_bracket,h₁_val,h₂_val,e₁_val,e₂_val,f₁_val,f₂_val,
    val_smul,val_zero,val_add]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]))

lemma h₁e₁ : ⁅h₁,e₁⁆ = (2:ℂ) • e₁ := by brackets
lemma h₁e₂ : ⁅h₁,e₂⁆ = (-1:ℂ) • e₂ := by brackets
lemma h₂e₁ : ⁅h₂,e₁⁆ = (-1:ℂ) • e₁ := by brackets
lemma h₂e₂ : ⁅h₂,e₂⁆ = (2:ℂ) • e₂ := by brackets
lemma h₁f₁ : ⁅h₁,f₁⁆ = (-2:ℂ) • f₁ := by brackets
lemma h₁f₂ : ⁅h₁,f₂⁆ = (1:ℂ) • f₂ := by brackets
lemma h₂f₁ : ⁅h₂,f₁⁆ = (1:ℂ) • f₁ := by brackets
lemma h₂f₂ : ⁅h₂,f₂⁆ = (-2:ℂ) • f₂ := by brackets
lemma e₁f₁ : ⁅e₁,f₁⁆ = h₁ := by brackets
lemma e₂f₂ : ⁅e₂,f₂⁆ = h₂ := by brackets
lemma e₁f₂ : ⁅e₁,f₂⁆ = 0 := by brackets
lemma e₂f₁ : ⁅e₂,f₁⁆ = 0 := by brackets
lemma h₁h₂ : ⁅h₁,h₂⁆ = 0 := by brackets

/-- The six matrices and E₁₃ = [e₁,e₂], E₃₁ = [f₂,f₁] span the algebra. -/
lemma expand (x : L) : x = x.val 0 0 • h₁ + (x.val 0 0+x.val 1 1) • h₂ + x.val 0 1 • e₁ +
    x.val 1 2 • e₂ + x.val 1 0 • f₁ + x.val 2 1 • f₂ + x.val 0 2 • ⁅e₁,e₂⁆ + x.val 2 0 • ⁅f₂,f₁⁆ := by
  have t : Matrix.trace x.val = 0 := x.property
  rw [Matrix.trace_fin_three] at t
  apply Subtype.ext
  simp only [SpecialLinear.sl_bracket,h₁_val,h₂_val,e₁_val,e₂_val,f₁_val,f₂_val,
    val_smul,val_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination t

section Modules
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

lemma lie_expand (x : L) (v : V) : ⁅x,v⁆ = x.val 0 0 • ⁅h₁,v⁆ + (x.val 0 0+x.val 1 1) • ⁅h₂,v⁆ +
    x.val 0 1 • ⁅e₁,v⁆ + x.val 1 2 • ⁅e₂,v⁆ + x.val 1 0 • ⁅f₁,v⁆ + x.val 2 1 • ⁅f₂,v⁆ +
    x.val 0 2 • (⁅e₁,⁅e₂,v⁆⁆-⁅e₂,⁅e₁,v⁆⁆) + x.val 2 0 • (⁅f₂,⁅f₁,v⁆⁆-⁅f₁,⁅f₂,v⁆⁆) := by
  conv_lhs => rw [expand x]
  simp only [add_lie,smul_lie,lie_lie]

/-- A subspace that the six matrices map into itself is invariant. -/
def ofStable (S : Submodule ℂ V) (s : ∀ y ∈ ({h₁,h₂,e₁,e₂,f₁,f₂} : Set L), ∀ x ∈ S, ⁅y,x⁆ ∈ S) :
    LieSubmodule ℂ L V :=
  { S with
    lie_mem := by
      intro x v hv
      change ⁅x,v⁆ ∈ S
      have a := s h₁ (by simp)
      have b := s h₂ (by simp)
      have c := s e₁ (by simp)
      have d := s e₂ (by simp)
      have p := s f₁ (by simp)
      have q := s f₂ (by simp)
      rw [lie_expand]
      refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
        ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> apply S.smul_mem
      · exact a v hv
      · exact b v hv
      · exact c v hv
      · exact d v hv
      · exact p v hv
      · exact q v hv
      · exact S.sub_mem (c _ (d v hv)) (d _ (c v hv))
      · exact S.sub_mem (q _ (p v hv)) (p _ (q v hv)) }
end Modules

/-! ### Step 4. Ideals -/
/-- [E_ij,E_jk] = E_ik for different i, j, k. -/
lemma E_mul (i j k : Fin 3) (a b c) : ⁅E i j a,E j k b⁆ = E i k c := by
  apply Subtype.ext
  rw [SpecialLinear.sl_bracket,E_val,E_val,E_val,Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ c.symm,sub_zero,mul_one]

lemma e₁e₂ : ⁅e₁,e₂⁆ = E 0 2 (by decide) := E_mul _ _ _ _ _ _
lemma f₂f₁ : ⁅f₂,f₁⁆ = E 2 0 (by decide) := E_mul _ _ _ _ _ _

lemma third : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide

/-- An ideal that contains one E_ij is the whole algebra. -/
lemma all_of_E (I : LieIdeal ℂ L) {i j : Fin 3} (ne : i ≠ j) (m : E i j ne ∈ I) : I = ⊤ := by
  have row {i j : Fin 3} {ne : i ≠ j} (m : E i j ne ∈ I) (k) (c : i ≠ k) : E i k c ∈ I := by
    by_cases q : j = k
    · subst k; exact m
    rw [← E_mul i j k ne q c]
    exact lie_mem_left ℂ L I _ _ m
  have col {i j : Fin 3} {ne : i ≠ j} (m : E i j ne ∈ I) (k) (c : k ≠ j) : E k j c ∈ I := by
    by_cases q : k = i
    · subst k; exact m
    rw [← E_mul k i j q ne c]
    exact lie_mem_right ℂ L I _ _ m
  have all (p q : Fin 3) (c : p ≠ q) : E p q c ∈ I := by
    by_cases r : p = j
    · obtain ⟨k,k1,k2⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := third i j
      subst p
      exact row (col (row m k k1) j k2) q c
    · exact row (col m p r) q c
  have a := all 0 1 (by decide)
  have b := all 1 2 (by decide)
  have h1 : h₁ ∈ I := by rw [← e₁f₁]; exact lie_mem_left ℂ L I _ _ a
  have h2 : h₂ ∈ I := by rw [← e₂f₂]; exact lie_mem_left ℂ L I _ _ b
  rw [eq_top_iff]
  intro x _
  rw [expand x,e₁e₂,f₂f₁]
  have s (c : ℂ) {y : L} (hy : y ∈ I) : c • y ∈ I := I.smul_mem c hy
  exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem
    (s _ h1) (s _ h2)) (s _ a)) (s _ b)) (s _ (all _ _ _))) (s _ (all _ _ _)))
    (s _ (all _ _ _))) (s _ (all _ _ _))

/-- Step 4. The only ideals are 0 and the whole algebra. -/
lemma simple (I : LieIdeal ℂ L) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun z => hI ((LieSubmodule.toSubmodule_eq_bot I).mp z))
  have hx : x ∈ I := hx
  by_cases off : ∃ i j : Fin 3, i ≠ j ∧ x.val i j ≠ 0
  · -- [[x,E_ji],E_ji] = -2 x_ij E_ji
    obtain ⟨i,j,ne,nz⟩ := off
    have q : ⁅⁅x,E j i ne.symm⁆,E j i ne.symm⁆ = (-2*x.val i j) • E j i ne.symm := by
      apply Subtype.ext
      rw [SpecialLinear.sl_bracket,SpecialLinear.sl_bracket,val_smul,E_val]
      have z : (Matrix.single j i 1 * Matrix.single j i 1 : Matrix (Fin 3) (Fin 3) ℂ) = 0 :=
        Matrix.single_mul_single_of_ne _ _ _ _ ne _
      have w : Matrix.single j i 1 * x.val * Matrix.single j i 1 =
          x.val i j • (Matrix.single j i 1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [Matrix.single_mul_mul_single]; simp
      rw [sub_mul,mul_sub,Matrix.mul_assoc,z,Matrix.mul_zero,← Matrix.mul_assoc,w,
        ← Matrix.mul_assoc,z,Matrix.zero_mul]
      module
    have t := lie_mem_left ℂ L I _ (E j i ne.symm) (lie_mem_left ℂ L I _ (E j i ne.symm) hx)
    rw [q] at t
    exact all_of_E I ne.symm ((I.toSubmodule.smul_mem_iff (mul_ne_zero (by norm_num) nz)).mp t)
  · push Not at off
    -- x is diagonal, and two entries are different
    have diff : ∃ i j : Fin 3, i ≠ j ∧ x.val i i ≠ x.val j j := by
      by_contra c
      push Not at c
      have t : Matrix.trace x.val = 0 := x.property
      rw [Matrix.trace_fin_three,← c 0 1 (by decide),← c 0 2 (by decide)] at t
      have z : x.val 0 0 = 0 := by linear_combination t/3
      apply nx
      apply Subtype.ext
      ext i j
      by_cases q : i = j
      · subst j
        by_cases r : 0 = i
        · subst i; exact z
        · rw [← c 0 i r]; exact z
      · exact off i j q
    obtain ⟨i,j,ne,d⟩ := diff
    have q : ⁅x,E i j ne⁆ = (x.val i i-x.val j j) • E i j ne := by
      have dg : x.val = Matrix.diagonal fun i => x.val i i := by
        ext a b
        by_cases r : a = b
        · subst b; simp
        · rw [Matrix.diagonal_apply_ne _ r,off a b r]
      apply Subtype.ext
      rw [SpecialLinear.sl_bracket,val_smul,E_val,dg]
      ext a b
      simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,
        Matrix.single_apply,Matrix.diagonal_apply_eq,smul_eq_mul]
      split_ifs with r
      · obtain ⟨rfl,rfl⟩ := r; ring
      · ring
    have t := lie_mem_left ℂ L I _ (E i j ne) hx
    rw [q] at t
    exact all_of_E I ne ((I.toSubmodule.smul_mem_iff (sub_ne_zero.mpr d)).mp t)

/-- Step 4. There is no solvable ideal except 0, as the algebra is spanned by brackets. -/
lemma noSolvable (I : LieIdeal ℂ L) (hI : IsSolvable I) : I = ⊥ := by
  apply Maps.no_solvable _ simple I hI
  apply all_of_E _ (i := 0) (j := 1) (by decide)
  rw [← E_mul 0 2 1 (by decide) (by decide) (by decide)]
  exact LieSubmodule.lie_mem_lie trivial trivial
end
end Arche.Lessons.LieRepresentations.Sl3
