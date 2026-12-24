import Arche.Lessons.IntegralGeometry.SurfacePolyhedron

/-!
# Four plates in a cube (`geo.integral.false-nested`)
-/

namespace Arche.Lessons.IntegralGeometry.FalseNested
open Set Real MeasureTheory Metric Measure CauchyMean CauchySurface SurfacePolyhedron
open scoped ENNReal
noncomputable section

/-- The plate `[0,1]² × [2k/2N,(2k+1)/2N]`. -/
def plate (N k : ℕ) : Set Space :=
  {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc (2*k/(2*N) : ℝ) ((2*k+1)/(2*N))}

/-- A stack of `N` plates. -/
def stack (N : ℕ) : Set Space := ⋃ k ∈ Finset.range N, plate N k

lemma isClosed_plate (N k : ℕ) : IsClosed (plate N k) := by
  have h (i : Fin 3) (a b : ℝ) : IsClosed {x : Space | x i ∈ Icc a b} :=
    isClosed_Icc.preimage (by fun_prop : Continuous fun x : Space => x i)
  exact (h 0 0 1).inter ((h 1 0 1).inter (h 2 _ _))

lemma mem_stack {N : ℕ} (hN : 0 < N) {x : Space} : x ∈ stack N ↔ x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧
    ∃ k < N, (2*k:ℝ) ≤ x 2*(2*N) ∧ x 2*(2*N) ≤ 2*k+1 := by
  have h : (0:ℝ) < 2*N := by positivity
  have e (k : ℕ) : x 2 ∈ Icc (2*k/(2*N) : ℝ) ((2*k+1)/(2*N)) ↔
      (2*k:ℝ) ≤ x 2*(2*N) ∧ x 2*(2*N) ≤ 2*k+1 := by rw [mem_Icc,div_le_iff₀ h,le_div_iff₀ h]
  simp only [stack,plate,mem_iUnion,Finset.mem_range,mem_ofPred_eq,e]
  constructor
  · rintro ⟨k,hk,h0,h1,h2⟩; exact ⟨h0,h1,k,hk,h2⟩
  · rintro ⟨h0,h1,k,hk,h2⟩; exact ⟨k,hk,h0,h1,h2⟩

lemma stack_sub {N : ℕ} (hN : 0 < N) : stack N ⊆ cube 0 1 := by
  intro x hx
  obtain ⟨h0,h1,k,hk,h2,h3⟩ := (mem_stack hN).mp hx
  have hN' : (0:ℝ) < 2*N := by positivity
  have hk' : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
  have h4 : x 2 ∈ Icc (0:ℝ) 1 := by
    constructor
    · by_contra! h; nlinarith [mul_neg_of_neg_of_pos h hN',(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · by_contra! h; nlinarith
  intro i
  fin_cases i <;> simpa using (by assumption)

lemma compact_stack {N : ℕ} (hN : 0 < N) : IsCompact (stack N) :=
  (cube_compact 0 1).of_isClosed_subset
    (isClosed_biUnion_finset fun k _ => isClosed_plate N k) (stack_sub hN)

/-- The plates of a stack are disjoint. -/
lemma disjoint_plates {N k l : ℕ} (hN : 0 < N) (hkl : k ≠ l) : Disjoint (plate N k) (plate N l) := by
  have h : (0:ℝ) < 2*N := by positivity
  rw [Set.disjoint_left]
  rintro x ⟨-,-,h1,h2⟩ ⟨-,-,h3,h4⟩
  rw [div_le_iff₀ h] at h1 h3
  rw [le_div_iff₀ h] at h2 h4
  rcases hkl.lt_or_gt with h|h
  · have : (k:ℝ)+1 ≤ l := by exact_mod_cast h
    linarith
  · have : (l:ℝ)+1 ≤ k := by exact_mod_cast h
    linarith

/-- The squares at the bottom and at the top of the plates belong to the border. -/
lemma square_sub {N j : ℕ} (hN : 0 < N) (hj : j < 2*N) :
    square 2 (j/(2*N)) 0 1 ⊆ frontier (stack N) := by
  have hN' : (0:ℝ) < 2*N := by positivity
  rintro x ⟨hx,hsq⟩
  have h0 : x 0 ∈ Icc (0:ℝ) 1 := by simpa using hsq 0 (by decide)
  have h1 : x 1 ∈ Icc (0:ℝ) 1 := by simpa using hsq 1 (by decide)
  have hx2 : x 2*(2*N) = j := by rw [hx,div_mul_cancel₀ _ hN'.ne']
  rw [(compact_stack hN).isClosed.frontier_eq]
  have hpar : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
  set m := j/2
  have hm : m < N := by omega
  -- a direction in which the plate ends
  obtain ⟨σ,hσ,hout⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ,
      ¬ ((2*k:ℝ) ≤ j+σ*ε ∧ j+σ*ε ≤ 2*k+1) := by
    rcases hpar with h|h
    · refine ⟨-1,by simp,fun ε h1 h2 k => ?_⟩
      rintro ⟨h3,h4⟩
      rw [h] at h3 h4; push_cast at h3 h4
      have h5 : (k:ℝ) < m := by linarith
      have h6 : (k:ℝ)+1 ≤ m := by exact_mod_cast (Nat.cast_lt.mp h5)
      linarith
    · refine ⟨1,by simp,fun ε h1 h2 k => ?_⟩
      rintro ⟨h3,h4⟩
      rw [h] at h3 h4; push_cast at h3 h4
      have h5 : (m:ℝ) < k := by linarith
      have h6 : (m:ℝ)+1 ≤ k := by exact_mod_cast (Nat.cast_lt.mp h5)
      linarith
  constructor
  · refine (mem_stack hN).mpr ⟨h0,h1,m,hm,?_⟩
    rw [hx2]
    rcases hpar with h|h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  · intro hi
    have hev := (show Continuous fun s : ℝ => x+s • EuclideanSpace.single (2:Fin 3) (1:ℝ) by
      fun_prop).continuousAt.preimage_mem_nhds (x := 0) (by simpa using mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hev
    let s := min ε (1/(2*N))/2
    have hs : 0 < s := by positivity
    have hs1 : s < ε := by have := min_le_left ε (1/(2*N)); simp only [s]; linarith
    have hs2 : s*(2*N) < 1 := by
      have h2 := min_le_right ε (1/(2*N) : ℝ)
      have h3 : s < 1/(2*N) := by simp only [s]; linarith [show (0:ℝ) < 1/(2*N) by positivity]
      exact (lt_div_iff₀ hN').mp h3
    have hmem : σ*s ∈ ball (0:ℝ) ε := by
      rw [mem_ball_zero_iff,norm_mul,Real.norm_eq_abs,hσ,one_mul,norm_of_nonneg hs.le]; exact hs1
    obtain ⟨-,-,k,-,h2⟩ := (mem_stack hN).mp (hb hmem)
    refine hout (s*(2*N)) (by positivity) hs2 k ?_
    have e : (x+(σ*s) • EuclideanSpace.single (2:Fin 3) (1:ℝ)) 2*(2*N) = j+σ*(s*(2*N)) := by
      simp [add_mul,hx2]; ring
    rwa [e] at h2

/-- The border of a stack of `N` plates has at least the area `2N`. -/
lemma stack_area {N : ℕ} (hN : 0 < N) : (2*N : ℝ≥0∞) ≤ μHE[2] (frontier (stack N)) := by
  have hN' : (0:ℝ) < 2*N := by positivity
  let S (j : Fin (2*N)) : Set Space := square 2 ((j:ℕ)/(2*N)) 0 1
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (Fin.ext ?_)
    have h := hi.1.symm.trans hj.1
    rw [div_left_inj₀ hN'.ne'] at h
    exact_mod_cast h
  have hmeas (j) : MeasurableSet (S j) := by
    have hc (i : Fin 3) : Measurable fun x : Space => x i := by fun_prop
    have e : S j = {x : Space | x 2 = ((j:ℕ):ℝ)/(2*N)} ∩ ⋂ i, ⋂ (_ : i ≠ 2), {x | x i ∈ Icc ((0:Space) i) ((0:Space) i+1)} := by
      ext; simp [S,square]
    rw [e]
    exact (measurableSet_eq_fun (hc 2) measurable_const).inter
      (.iInter fun i => .iInter fun _ => hc i measurableSet_Icc)
  calc (2*N : ℝ≥0∞) = ∑ j, μHE[2] (S j) := by simp [S,measure_square]
    _ = μHE[2] (⋃ j, S j) := by rw [measure_iUnion hdis hmeas,tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset fun j => square_sub hN j.2)

/-- Certifies `geo.integral.false-nested.witness`. The set `K = stack 4` is the union of the four
disjoint plates `[0,1]² × [2k/8,(2k+1)/8]`. It is compact and lies in the unit cube `L`, which is a
convex body. The border of `K` has at least the area `8`, and the border of `L` has the area `6`. So
the claim is false. Stacks of more plates in the same cube have borders of arbitrarily great area. -/
theorem false_nested :
    stack 4 = {x : Space | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 ∧
      ∃ k : ℕ, k < 4 ∧ x 2 ∈ Icc (2*k/8 : ℝ) ((2*k+1)/8)} ∧
    (∀ k l, k ≠ l → Disjoint (plate 4 k) (plate 4 l)) ∧
    IsCompact (stack 4) ∧ stack 4 ⊆ cube 0 1 ∧
    Convex ℝ (cube 0 1) ∧ IsCompact (cube 0 1) ∧ (interior (cube 0 1)).Nonempty ∧
    8 ≤ μHE[2] (frontier (stack 4)) ∧ μHE[2] (frontier (cube 0 1)) = 6 ∧
    ¬ (∀ L K : Set Space, Convex ℝ L → IsCompact L → (interior L).Nonempty → IsCompact K → K ⊆ L →
      μHE[2] (frontier K) ≤ μHE[2] (frontier L)) ∧
    ∀ C : ℝ≥0∞, C < ∞ → ∃ N, IsCompact (stack N) ∧ stack N ⊆ cube 0 1 ∧
      C < μHE[2] (frontier (stack N)) := by
  have h8 : (8:ℝ≥0∞) ≤ μHE[2] (frontier (stack 4)) := by
    have h := stack_area (N := 4) (by norm_num)
    norm_num at h ⊢; exact h
  have h6 : μHE[2] (frontier (cube 0 1)) = 6 := by
    rw [(surface_cube 0 one_pos).1]; simp
  have hi : (interior (cube 0 1)).Nonempty := ⟨_,cube_centre 0 one_pos⟩
  have hc := compact_stack (N := 4) (by norm_num)
  have hs := stack_sub (N := 4) (by norm_num)
  refine ⟨?_,fun k l h => disjoint_plates (by norm_num) h,hc,hs,cube_convex 0 1,cube_compact 0 1,hi,
    h8,h6,fun h => ?_,fun C hC => ?_⟩
  · ext x
    have e (k : ℕ) : x 2 ∈ Icc (2*k/8 : ℝ) ((2*k+1)/8) ↔ (2*k:ℝ) ≤ x 2*8 ∧ x 2*8 ≤ 2*k+1 := by
      rw [mem_Icc,div_le_iff₀ (by norm_num),le_div_iff₀ (by norm_num)]
    rw [mem_stack (by norm_num)]
    simp only [mem_ofPred_eq,e,show (2:ℝ)*((4:ℕ):ℝ) = 8 by norm_num]
  · have h1 := h8.trans (h _ _ (cube_convex 0 1) (cube_compact 0 1) hi hc hs)
    rw [h6] at h1
    norm_num at h1
  · obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hC.ne
    refine ⟨n+1,compact_stack n.succ_pos,stack_sub n.succ_pos,hn.trans_le ?_⟩
    refine le_trans ?_ (stack_area n.succ_pos)
    norm_cast; omega

end
end Arche.Lessons.IntegralGeometry.FalseNested
