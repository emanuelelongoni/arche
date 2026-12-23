import Arche.Lessons.GraphSpectra.CancellingCycles
import Mathlib
open Finset
namespace Arche.Lessons.GraphSpectra.BipartiteTrees
noncomputable section
variable {m n : ℕ}

abbrev Vec (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

def lap (v : Vec m n) : Vec m n :=
  (fun i => n * v.1 i - ∑ j, v.2 j, fun j => m * v.2 j - ∑ i, v.1 i)

def block (m n : ℕ) (a b : ℝ) : Vec m n := (fun _ => a, fun _ => b)

/-- x.comb.spectra.bipartite-trees.solution,
the four families of eigenvector equations. -/
theorem equations (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0) :
    lap (x, (0 : Fin n → ℝ)) = (n:ℝ) • (x, (0 : Fin n → ℝ)) ∧
    lap ((0 : Fin m → ℝ), y) = (m:ℝ) • ((0 : Fin m → ℝ), y) ∧
    lap (block m n 1 1) = 0 ∧
    lap (block m n n (-m:ℝ)) = ((m:ℝ)+n) • block m n n (-m:ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [lap, block, hx, hy] <;> ring

def pairing (u v : Vec m n) := (∑ i, u.1 i * v.1 i) + ∑ j, u.2 j * v.2 j

/-- x.comb.spectra.bipartite-trees.solution. Orthogonality does not require distinct degrees. -/
theorem orthogonal (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : ∑ i, x i = 0) (hy : ∑ j, y j = 0) (a b : ℝ) :
    pairing (x, 0) (0, y) = 0 ∧
    pairing (x, (0 : Fin n → ℝ)) (block m n a b) = 0 ∧
    pairing ((0 : Fin m → ℝ), y) (block m n a b) = 0 ∧
    pairing (block m n 1 1) (block m n n (-m:ℝ)) = 0 := by
  simp [pairing, block, ← sum_mul, hx, hy]
  ring

/-- x.comb.spectra.bipartite-trees.solution. Each side loses one dimension. -/
theorem dimension (k : ℕ) (hk : 1 ≤ k) :
    Module.finrank ℝ (LinearMap.ker (∑ i : Fin k, LinearMap.proj i :
      (Fin k → ℝ) →ₗ[ℝ] ℝ)) = k - 1 := by
  let s : (Fin k → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have sur : Function.Surjective s := by
    intro t
    refine ⟨fun i => if i = ⟨0,hk⟩ then t else 0, ?_⟩
    simp [s, LinearMap.sum_apply]
  have h := s.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur] at h
  simp at h
  change Module.finrank ℝ (LinearMap.ker s) = _
  omega

/-- x.comb.spectra.bipartite-trees.solution. Exhibit the span by subtracting
the two side averages and resolving the remaining block constants. -/
theorem spanning (hm : 1 ≤ m) (hn : 1 ≤ n) (v : Vec m n) :
    ∃ (x : Fin m → ℝ) (y : Fin n → ℝ) (c t : ℝ),
      (∑ i, x i) = 0 ∧ (∑ j, y j) = 0 ∧
      v = (x, y) + c • block m n 1 1 + t • block m n n (-m:ℝ) := by
  let a := (∑ i, v.1 i) / (m:ℝ)
  let b := (∑ j, v.2 j) / (n:ℝ)
  let t := (a-b) / ((m:ℝ)+n)
  have mp : (0:ℝ) < m := by positivity
  have np : (0:ℝ) < n := by positivity
  have et : t * ((m:ℝ)+n) = a-b := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun i => v.1 i - a, fun j => v.2 j - b, a - t*n, t, ?_, ?_, ?_⟩
  · simp [sum_sub_distrib, a, mul_div_cancel₀ _ mp.ne']
  · simp [sum_sub_distrib, b, mul_div_cancel₀ _ np.ne']
  · ext <;> simp [block]
    linarith

open Matrix Polynomial SimpleGraph Module
section
variable {U : Type} [Fintype U] [DecidableEq U]
noncomputable def pencil (L : Matrix U U ℝ) : Matrix U U ℝ[X] :=
  Matrix.of fun i j => C (L i j) + X * C (if i = j then 1 else 0)

noncomputable def row (L : Matrix U U ℝ) (i : U) :=
  Matrix.of fun x y => if x = i then (if x = y then (1:ℝ) else 0) else L x y

lemma linearTerms (L : Matrix U U ℝ) :
    eval 0 (derivative (pencil L).det) = ∑ i, (row L i).det := by
  conv_lhs => rw [← det_transpose, det_apply']
  simp_rw [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, Finset.mul_sum]
  rw [sum_comm, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [← det_transpose, det_apply']
  simp only [eval_finsetSum]
  apply sum_congr rfl
  intro σ _
  rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
  simp only [transpose_apply, pencil, of_apply, derivative_add, derivative_C,
    derivative_mul, derivative_X, eval_mul, eval_intCast, eval_prod, eval_add,
    eval_C, eval_X, zero_mul, mul_zero, add_zero, zero_add, one_mul]
  congr 2
  · apply prod_congr rfl
    intro j hj
    simp [row, (mem_erase.mp hj).1]
  · simp [row]

open CancellingCycles in
lemma cofactor (G : SimpleGraph U) [DecidableRel G.Adj] (i : U) :
    (row (G.lapMatrix ℝ) i).det =
      (Nat.card {T : {H : SimpleGraph U // H.IsTree} // T.val ≤ G} : ℝ) := by
  rw [← CancellingCycles.spanning, ← expansion _ i]
  suffices G.lapMatrix ℝ = CancellingCycles.lap
      (fun e => if e ∈ G.edgeSet then (1:ℝ) else 0) by rw [this]; congr 1; ext; simp [row,pinned]; congr 4; funext e; split_ifs <;> rfl
  ext x y
  by_cases h : x = y
  · subst y
    have e (z) : (if x = z then (0:ℝ) else if s(x,z) ∈ G.edgeSet then 1 else 0) =
        if G.Adj x z then 1 else 0 := by
      by_cases a : x = z <;> simp [a]
    simp only [CancellingCycles.lap,of_apply,ite_true,e]
    simp [lapMatrix,degMatrix,adjMatrix_apply,
      show univ.filter (G.Adj x) = G.neighborFinset x by ext; simp]
  · simp [CancellingCycles.lap,lapMatrix,degMatrix,adjMatrix_apply,h]

lemma spectral {J : Type} [Fintype J] (e : U ≃ J) (L : Matrix U U ℝ)
    (v : J → U → ℝ) (μ : J → ℝ)
    (eig : ∀ j, L *ᵥ v j = μ j • v j)
    (span : ∀ f : U → ℝ, ∃ c : J → ℝ, ∀ i, ∑ j, v j i * c j = f i) :
    (pencil L).det = ∏ j, (X + C (μ j)) := by
  let B : Matrix U U ℝ := Matrix.of fun i j => v (e j) i
  have unit : IsUnit B := by
    apply mulVec_surjective_iff_isUnit.mp
    intro f
    obtain ⟨c,h⟩ := span f
    exact ⟨c ∘ e, funext fun i => (Fintype.sum_equiv e _ (fun j => v j i * c j)
      (fun j => rfl)).trans (h i)⟩
  let P := (C : ℝ →+* ℝ[X]).mapMatrix B
  have nz : P.det ≠ 0 := by
    unfold P
    rw [← RingHom.map_det]
    exact (unit.map Matrix.detMonoidHom |>.map C).ne_zero
  have eq : pencil L * P = P * diagonal (fun j => X + C (μ (e j))) := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have h := congrFun (eig (e j)) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp [pencil,P,B,add_mul,sum_add_distrib,← map_mul,← map_sum,h]
    rw [map_mul]; ring
  apply mul_right_cancel₀ nz
  rw [← det_mul,eq,det_mul,det_diagonal,mul_comm]
  congr 1
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)
end

abbrev side (k : ℕ) := LinearMap.ker (∑ i : Fin k, LinearMap.proj i :
      (Fin k → ℝ) →ₗ[ℝ] ℝ)
def basis (k : ℕ) (h : 1 ≤ k) := finBasisOfFinrankEq ℝ (side k) (dimension k h)
lemma zeroSum {k : ℕ} (x : side k) : ∑ i, x.val i = 0 := by
  have h := LinearMap.mem_ker.mp x.property
  simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using h

abbrev V (m n : ℕ) := Fin m ⊕ Fin n
abbrev J (m n : ℕ) := Fin (m-1) ⊕ Fin (n-1) ⊕ Unit ⊕ Unit
def joinV (v : Vec m n) : V m n → ℝ := Sum.elim v.1 v.2
abbrev K (m n : ℕ) := completeBipartiteGraph (Fin m) (Fin n)
open scoped Classical
lemma action (v : Vec m n) : (K m n).lapMatrix ℝ *ᵥ joinV v = joinV (lap v) := by
  ext i
  rw [lapMatrix_mulVec_apply', show (K m n).neighborFinset i = univ.filter ((K m n).Adj i) by ext; simp,
    sum_filter,Fintype.sum_sum_type]
  cases i <;> simp [K,completeBipartiteGraph,joinV,lap,sum_sub_distrib]

lemma expandSide {k : ℕ} (h : 1 ≤ k) (x : side k) (i : Fin k) :
    ∑ j, (basis k h j).val i * ((basis k h).repr x j) = x.val i := by
  have a := congrArg (fun z : side k => z.val i) ((basis k h).sum_repr x)
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_comm] using a

/-- x.comb.spectra.bipartite-trees.solution. Four blocks diagonalise the pencil. -/
theorem spectrum (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (pencil ((K m n).lapMatrix ℝ)).det =
    (X + C (n:ℝ))^(m-1) * ((X + C (m:ℝ))^(n-1) * (X * (X + C ((m:ℝ)+n)))) := by
  let e : V m n ≃ J m n := Fintype.equivOfCardEq (by simp [V,J]; omega)
  let v : J m n → Vec m n := Sum.elim (fun i => ((basis m hm i).val,0))
    (Sum.elim (fun j => (0,(basis n hn j).val))
      (Sum.elim (fun _ => block m n 1 1) (fun _ => block m n n (-m:ℝ))))
  let μ : J m n → ℝ := Sum.elim (fun _ => n)
    (Sum.elim (fun _ => m) (Sum.elim (fun _ => 0) (fun _ => (m:ℝ)+n)))
  have eig (j : J m n) : lap (v j) = μ j • v j := by
    rcases j with i|i|i|i
    · exact (equations _ (0 : Fin n → ℝ) (zeroSum (basis m hm i)) (by simp)).1
    · exact (equations (0 : Fin m → ℝ) _ (by simp) (zeroSum (basis n hn i))).2.1
    · simpa [v,μ] using (equations (0 : Fin m → ℝ) (0 : Fin n → ℝ) (by simp) (by simp)).2.2.1
    · exact (equations (0 : Fin m → ℝ) (0 : Fin n → ℝ) (by simp) (by simp)).2.2.2
  rw [spectral e _ (fun j => joinV (v j)) μ]
  · simp [J,Fintype.prod_sum_type,μ]
  · intro j
    rw [action,eig]
    funext i; cases i <;> rfl
  · intro f
    obtain ⟨x,y,c,t,hx,hy,h⟩ := spanning hm hn (f ∘ Sum.inl,f ∘ Sum.inr)
    let u : side m := ⟨x,by simp [LinearMap.mem_ker,LinearMap.sum_apply,hx]⟩
    let w : side n := ⟨y,by simp [LinearMap.mem_ker,LinearMap.sum_apply,hy]⟩
    refine ⟨Sum.elim (fun i => (basis m hm).repr u i)
      (Sum.elim (fun j => (basis n hn).repr w j) (Sum.elim (fun _ => c) (fun _ => t))), ?_⟩
    intro i
    have a := congrArg (fun z => joinV z i) h
    cases i <;> simp [Fintype.sum_sum_type,v,joinV,block,expandSide] at a ⊢ <;>
      simp [u,w] <;> linarith

/-- x.comb.spectra.bipartite-trees.solution. Apply the linear coefficient
argument of the tree eigenvalue formula on the original vertex type. -/
theorem count (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card {T : {H : SimpleGraph (V m n) // H.IsTree} // T.val ≤ K m n} =
      m^(n-1) * n^(m-1) := by
  have a := linearTerms ((K m n).lapMatrix ℝ)
  simp_rw [cofactor] at a
  rw [spectrum hm hn] at a
  simp [derivative_mul] at a
  apply_fun (fun x : ℕ => (x:ℝ)) using Nat.cast_injective
  push_cast
  apply mul_left_cancel₀ (by positivity : (m:ℝ)+n ≠ 0)
  rw [Nat.card_eq_fintype_card,← a]
  ring

end
end Arche.Lessons.GraphSpectra.BipartiteTrees
