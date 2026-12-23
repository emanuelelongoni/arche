import Mathlib

open Finset Matrix SimpleGraph
noncomputable section
namespace Arche.Lessons.GraphSpectra.Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Module WithLp
abbrev I := Fin 10
abbrev M := Matrix I I ℝ
abbrev E := EuclideanSpace ℝ I

def pair : I → Finset (Fin 5) :=
  ![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}]
def a (i j : I) : ℕ := if Disjoint (pair i) (pair j) then 1 else 0
def P (p : Equiv.Perm I) : M := Matrix.of fun i j => (a (p i) (p j) : ℝ)
def J : M := Matrix.of fun _ _ => 1

set_option maxHeartbeats 800000 in
lemma counts : (∀ i, ∑ j, a i j = 3) ∧
    ∀ i j, (∑ k, a i k * a k j) + a i j = (if i = j then 2 else 0) + 1 := by
  decide +kernel

lemma labels : (∀ i, (pair i).card = 2) ∧
    (∀ i j, pair i = pair j → i = j) ∧
    (∀ s : Finset (Fin 5), s.card = 2 → ∃ i, pair i = s) := by
  decide +kernel

variable (p : Equiv.Perm I)
lemma rows (i : I) : ∑ j, P p i j = 3 := by
  simp only [P,of_apply,← Nat.cast_sum]
  rw [Equiv.sum_comp p (a (p i)),counts.1]
  norm_num

lemma symmP (i j : I) : P p i j = P p j i := by
  simp only [P,of_apply,a,disjoint_comm (a := pair (p i)) (b := pair (p j))]

lemma diagP (i : I) : P p i i = 0 := by
  have ne : pair (p i) ≠ ∅ := by
    intro h
    have := labels.1 (p i)
    simp [h] at this
  simp [P,a,ne]

lemma poly : P p * P p + P p = (2 : ℝ) • (1 : M) + J := by
  ext i j
  have h := counts.2 (p i) (p j)
  rw [← Equiv.sum_comp p (fun k => a (p i) k * a k (p j))] at h
  simp only [P,Matrix.add_apply,Matrix.of_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,J]
  simp only [Equiv.apply_eq_iff_eq] at h
  split_ifs at * <;> (norm_num at *; exact_mod_cast h)

lemma constEig : P p *ᵥ (1 : I → ℝ) = (3 : ℝ) • (1 : I → ℝ) := by
  funext i
  simp [mulVec,dotProduct,rows]

lemma orth {f : I → ℝ} {r : ℝ} (e : P p *ᵥ f = r • f) (ne : r ≠ 3) :
    ∑ i, f i = 0 := by
  have h := congrArg (fun x : I → ℝ => ∑ i, x i) e
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,← mul_sum] at h
  rw [sum_comm] at h
  have col (j : I) : ∑ i, P p i j = 3 := by
    simp_rw [fun i => symmP p i j]
    exact rows p j
  simp_rw [← sum_mul,col,← mul_sum] at h
  exact (mul_eq_zero.mp (show (r-3) * ∑ i, f i = 0 by linarith)).resolve_left (sub_ne_zero.mpr ne)

lemma allJ (f : I → ℝ) (i : I) : (J *ᵥ f) i = ∑ j, f j := by simp [J,mulVec,dotProduct]

lemma quadratic {f : I → ℝ} {r : ℝ} (e : P p *ᵥ f = r • f) (i : I) :
    (r^2+r-2) * f i = ∑ j, f j := by
  have h := congrArg (fun B : M => (B *ᵥ f) i) (poly p)
  simp only [add_mulVec,← mulVec_mulVec,e,mulVec_smul,smul_mulVec,one_mulVec,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,allJ] at h
  linarith

lemma roots {f : I → ℝ} {r : ℝ} (e : P p *ᵥ f = r • f) (nf : f ≠ 0) :
    r = 3 ∨ r = 1 ∨ r = -2 := by
  by_cases ne : r = 3
  · exact Or.inl ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nf
  have h := quadratic p e i
  rw [orth p e ne] at h
  have eq := (mul_eq_zero.mp h).resolve_right hi
  have z : (r-1)*(r+2) = 0 := by linarith
  rcases mul_eq_zero.mp z with h|h <;> right <;> [left;right] <;> linarith

def space (r : ℝ) := Module.End.eigenspace (P p).toEuclideanLin r

lemma memSpace (r : ℝ) (f : E) :
    f ∈ space p r ↔ P p *ᵥ f.ofLp = r • f.ofLp := by
  rw [space,Module.End.mem_eigenspace_iff]
  exact (WithLp.ofLp_injective 2).eq_iff.symm

lemma threeDim : finrank ℝ (space p 3) = 1 := by
  let u : E := toLp 2 (1 : I → ℝ)
  have eq : space p 3 = Submodule.span ℝ {u} := by
    apply le_antisymm
    · intro f hf
      rw [memSpace] at hf
      rw [Submodule.mem_span_singleton]
      refine ⟨(∑ i, f i)/10, ?_⟩
      ext i
      have h := quadratic p hf i
      change ((∑ i, f i)/10) * 1 = f.ofLp i
      linarith
    · rw [Submodule.span_singleton_le_iff_mem,memSpace]
      exact constEig p
  rw [eq,finrank_span_singleton]
  intro e
  have h := congrArg (fun x : E => x 0) e
  simp [u] at h

lemma dimensions : finrank ℝ (space p 1) = 5 ∧ finrank ℝ (space p (-2)) = 4 := by
  have herm : (P p).IsHermitian := by
    ext i j
    simp [symmP p j i]
  have sym := isSymmetric_toEuclideanLin_iff.mpr herm
  let l := herm.eigenvalues₀
  have card (r : ℝ) : (univ.filter fun i => l i = r).card = finrank ℝ (space p r) :=
    sym.card_filter_eigenvalues_eq finrank_euclideanSpace r
  have tr : ∑ i, l i = 0 := by
    have h := herm.trace_eq_sum_eigenvalues
    simp only [IsHermitian.eigenvalues,RCLike.ofReal_real_eq_id,id_eq,Equiv.sum_comp] at h
    exact h.symm.trans (by simp [trace,diagP])
  have vals (i : Fin (Fintype.card I)) : l i = 3 ∨ l i = 1 ∨ l i = -2 := by
    let b := sym.eigenvectorBasis finrank_euclideanSpace
    apply roots p (f := (b i).ofLp)
    · exact congrArg (fun x : E => x.ofLp) (sym.apply_eigenvectorBasis finrank_euclideanSpace i)
    · intro e
      exact b.orthonormal.ne_zero i (WithLp.ofLp_injective 2 e)
  let c := fun r i => if l i = r then (1:ℝ) else 0
  have count (r : ℝ) : (∑ i, c r i) = finrank ℝ (space p r) := by simp [c,card]
  have num (i) : c 3 i + c 1 i + c (-2) i = 1 := by
    rcases vals i with h|h|h <;> norm_num [c,h]
  have wt (i) : 3 * c 3 i + c 1 i - 2 * c (-2) i = l i := by
    rcases vals i with h|h|h <;> norm_num [c,h]
  have n := sum_congr (s₁ := univ) rfl (fun i _ => num i)
  have t := sum_congr (s₁ := univ) rfl (fun i _ => wt i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,count,tr,threeDim] at n t
  norm_num [I] at n t
  constructor
  · exact_mod_cast (show (finrank ℝ (space p 1) : ℝ) = 5 by linarith)
  · exact_mod_cast (show (finrank ℝ (space p (-2)) : ℝ) = 4 by linarith)

-- Hoffman at degree 3 and least root -2. Squaring A+2I on the
-- centered vector gives the required Rayleigh inequality.
lemma independent (s : Finset I) (free : ∀ i ∈ s, ∀ j ∈ s, P p i j = 0) : s.card ≤ 4 := by
  let f := fun i => if i ∈ s then (1:ℝ) else 0
  let m : ℝ := s.card
  let g := f - (m / 10) • (1 : I → ℝ)
  have z : f ⬝ᵥ (P p *ᵥ f) = 0 := by
    unfold dotProduct mulVec
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [dotProduct]
      simp only [f,hi,↓reduceIte,one_mul]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ s
      · simp [free i hi j hj]
      simp [hj]
    simp [f,hi]
  have sym (x y : I → ℝ) : x ⬝ᵥ (P p *ᵥ y) = (P p *ᵥ x) ⬝ᵥ y := by
    have e : (P p)ᵀ = P p := by ext i j; exact symmP p j i
    rw [dotProduct_mulVec,← e,vecMul_transpose,e]
  have ff : f ⬝ᵥ f = m := by simp [dotProduct,f,m]
  have fo : f ⬝ᵥ 1 = m := by simp [dotProduct,f,m]
  have o : (1 : I → ℝ) ⬝ᵥ 1 = 10 := by norm_num [dotProduct,I]
  have of' := (dotProduct_comm (1 : I → ℝ) f).trans fo
  have orthg : ∑ i, g i = 0 := by
    have h : g ⬝ᵥ 1 = 0 := by
      unfold g
      rw [sub_dotProduct,fo,smul_dotProduct,o,smul_eq_mul]
      ring
    simpa [dotProduct] using h
  have gg : g ⬝ᵥ g = m - m^2/10 := by
    unfold g
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,ff,fo,of',o]
    ring
  have cross := sym 1 f
  rw [constEig,smul_dotProduct,smul_eq_mul,of'] at cross
  have q : g ⬝ᵥ (P p *ᵥ g) = -3*m^2/10 := by
    unfold g
    simp only [mulVec_sub,mulVec_smul,constEig,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,z,cross,fo,o]
    ring
  have j : J *ᵥ g = 0 := funext fun i => (allJ g i).trans orthg
  have h := congrArg (fun A : M => g ⬝ᵥ (A *ᵥ g)) (poly p)
  simp only [add_mulVec,← mulVec_mulVec,smul_mulVec,one_mulVec,j,add_zero,
    dotProduct_add,dotProduct_smul,smul_eq_mul] at h
  rw [sym g (P p *ᵥ g)] at h
  let w := P p *ᵥ g + (2:ℝ) • g
  have pos : 0 ≤ w ⬝ᵥ w := sum_nonneg fun _ _ => mul_self_nonneg _
  unfold w at pos
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm (P p *ᵥ g) g] at pos
  have lower : -2 * (g ⬝ᵥ g) ≤ g ⬝ᵥ (P p *ᵥ g) := by linarith
  have le : m ≤ 4 := by nlinarith
  unfold m at le
  exact_mod_cast le

def family := univ.filter fun i => (0 : Fin 5) ∈ pair i

/-- comb.spectra.eg-petersen. Multiplicities are eigenspace dimensions. -/
theorem exampleP :
    (∀ i, ∑ j, P p i j = 3) ∧ P p * P p + P p = (2:ℝ) • (1:M) + J ∧
    finrank ℝ (space p 3) = 1 ∧ finrank ℝ (space p 1) = 5 ∧
    finrank ℝ (space p (-2)) = 4 ∧
    (∀ s : Finset I, (∀ i ∈ s, ∀ j ∈ s, P p i j = 0) → s.card ≤ 4) ∧
    family.card = 4 ∧ ∀ i ∈ family, ∀ j ∈ family, P (Equiv.refl I) i j = 0 := by
  refine ⟨rows p,poly p,threeDim p,(dimensions p).1,(dimensions p).2,
    independent p,by decide,?_⟩
  intro i hi j hj
  have ne : ¬ Disjoint (pair i) (pair j) :=
    fun e => Finset.disjoint_left.mp e (mem_filter.mp hi).2 (mem_filter.mp hj).2
  simp [P,a,ne]

/-- x.comb.spectra.three-petersen.solution. Each permutation labels one copy. -/
theorem impossible (q r : Equiv.Perm I) : P p + P q + P r ≠ J - 1 := by
  intro eq
  let U := space p 1
  let W := space q 1
  have zero (s : Equiv.Perm I) (x : E) (hx : x ∈ space s 1) : ∑ i, x i = 0 :=
    orth s ((memSpace s 1 x).mp hx) (by norm_num)
  have proper : U ⊔ W < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro top
    have mem : toLp 2 (1 : I → ℝ) ∈ U ⊔ W := by rw [top]; trivial
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp mem
    have h := congrArg (fun z : E => ∑ i, z i) e
    simp [sum_add_distrib,zero p x hx,zero q y hy,I] at h
  have dim := Submodule.finrank_lt_finrank_of_lt proper
  rw [finrank_top,finrank_euclideanSpace,Fintype.card_fin] at dim
  have rank := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [show finrank ℝ U = 5 from (dimensions p).1,
      show finrank ℝ W = 5 from (dimensions q).1] at rank
  have nb : U ⊓ W ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at rank
    omega
  obtain ⟨f,⟨hf,hg⟩,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  have j : J *ᵥ f.ofLp = 0 := funext fun i => (allJ _ i).trans (zero p f hf)
  have eig : P r *ᵥ f.ofLp = (-3 : ℝ) • f.ofLp := by
    have h := congrArg (fun B : M => B *ᵥ f.ofLp) eq
    simp only [add_mulVec,sub_mulVec,one_mulVec,j,(memSpace p 1 f).mp hf,
      (memSpace q 1 f).mp hg,one_smul] at h
    funext i
    have he := congrFun h i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at he
    rw [Pi.smul_apply,smul_eq_mul]
    linarith
  have bad := roots r eig (fun e => ne (WithLp.ofLp_injective 2 e))
  norm_num at bad

end Arche.Lessons.GraphSpectra.Petersen
