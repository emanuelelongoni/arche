import Arche.Lessons.Simplicial.Euler

/-! The effect of one simplex on the homology over a field (step 1 of top.morse.inequalities.proof).
Index `k` counts vertices, as in `Simplicial.Chains`: a simplex of dimension `m` lies in the index
`m + 1`. The homology is the ordinary one (`false`), so the boundary of a vertex is `0`. -/
noncomputable section
namespace Arche.Lessons.Morse.OneSimplex
open Module Submodule
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Boundary

variable {V : Type} [Finite V] [LinearOrder V] (R : Type) [Field R]

local instance finiteE : Module.Finite R (E R V) := Module.Finite.of_basis (basis R)

/-- The dimension of the homology in the dimension `n`, not reduced. -/
def betti (K : Complex V) (n : ℕ) : ℕ := finrank R (H R K false (n+1))

variable {R}

/-- Homology is the space of cycles modulo the space of boundaries. -/
lemma cycles (K : Complex V) (n : ℕ) :
    betti R K n + finrank R (B R K false (n+1)) = finrank R (Z R K false (n+1)) := by
  have le : B R K false (n+1) ≤ Z R K false (n+1) := by
    rintro _ ⟨x,hx,rfl⟩
    exact dz false hx
  rw [← ((B R K false (n+1)).comap (Z R K false (n+1)).subtype).finrank_quotient_add_finrank,
    (comapSubtypeEquivOfLe le).finrank_eq]
  rfl

variable {L N : Complex V} {t : Finset V} {m : ℕ}
  (hN : N.faces = insert t L.faces) (ht : t ∉ L.faces) (hc : t.card = m + 1)
include hN hc

/-- The chains change only in the dimension of the new simplex. -/
lemma chainsOther {k : ℕ} (hk : k ≠ m + 1) : C R N k = C R L k := by
  refine le_antisymm (fun x hx => supports.mpr fun s hs => ?_)
    (monoC (by rw [hN]; exact Set.subset_insert _ _))
  obtain ⟨h,e⟩ := supports.mp hx s hs
  rw [hN] at h
  exact ⟨h.resolve_left fun e' => hk (by rw [← e,e',hc]),e⟩

/-- In the dimension of the new simplex `t` there is one more generator. -/
lemma chainsNew : C R N (m+1) = C R L (m+1) ⊔ span R {basis R t} := by
  apply le_antisymm
  · rw [← span_faces,span_le]
    rintro _ ⟨⟨s,h,e⟩,rfl⟩
    rw [hN] at h
    rcases h with rfl | h
    · exact Submodule.mem_sup_right (mem_span_singleton_self _)
    · have := basis_mem R h
      rw [e] at this
      exact Submodule.mem_sup_left this
  · refine sup_le (monoC (by rw [hN]; exact Set.subset_insert _ _)) ?_
    rw [span_singleton_le_iff_mem,← hc]
    exact basis_mem R (by rw [hN]; exact Set.mem_insert _ _)

lemma boundariesOther {k : ℕ} (hk : k ≠ m) : B R N false k = B R L false k := by
  unfold B
  rw [chainsOther hN hc (by omega)]

lemma cyclesOther {k : ℕ} (hk : k ≠ m + 1) : Z R N false k = Z R L false k := by
  unfold Z
  rw [chainsOther hN hc hk]

lemma boundariesNew :
    B R N false m = B R L false m ⊔ span R {diff R false (m+1) (basis R t)} := by
  unfold B
  rw [chainsNew hN hc,Submodule.map_sup,map_span,Set.image_singleton]

omit hN hc in
include ht in
/-- The new generator is not a chain of the old complex. -/
lemma fresh {c : E R V} (h : c ∈ C R L (m+1)) : basis R t - c ∉ C R L (m+1) := by
  intro g
  have := add_mem g h
  rw [sub_add_cancel] at this
  exact ht (supports.mp this t (by simp)).1

include ht in
/-- Step 1, first case. If `∂t = ∂c` with a chain `c` of the old complex, `t - c` is a new cycle. -/
lemma creates {c : E R V} (h : c ∈ C R L (m+1))
    (e : diff R false (m+1) (basis R t) = diff R false (m+1) c) (n : ℕ) :
    betti R N n = betti R L n + if n = m then 1 else 0 := by
  have bounds (k : ℕ) : B R N false k = B R L false k := by
    by_cases hk : k = m
    · subst hk
      rw [boundariesNew hN hc,sup_eq_left,span_singleton_le_iff_mem,e]
      exact ⟨c,h,rfl⟩
    · exact boundariesOther hN hc hk
  have a := cycles (R := R) N n
  have b := cycles (R := R) L n
  rw [bounds] at a
  by_cases hn : n = m
  · subst hn
    have new : Z R N false (n+1) = Z R L false (n+1) ⊔ span R {basis R t - c} := by
      have cyc : diff R false (n+1) (basis R t - c) = 0 := by rw [map_sub,e,sub_self]
      apply le_antisymm
      · rintro x ⟨hx,hz⟩
        rw [SetLike.mem_coe,chainsNew hN hc] at hx
        obtain ⟨y,hy,z,hz',rfl⟩ := mem_sup.mp hx
        obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz'
        have hw : y + r • c ∈ Z R L false (n+1) := by
          refine ⟨add_mem hy (smul_mem _ _ h),?_⟩
          have hz : diff R false (n+1) (y + r • basis R t) = 0 := hz
          change diff R false (n+1) (y + r • c) = 0
          rw [← hz]
          simp only [map_add,map_smul,e]
        have : y + r • basis R t = (y + r • c) + r • (basis R t - c) := by
          rw [smul_sub]; abel
        rw [this]
        exact add_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
      · refine sup_le (fun x hx => ⟨?_,hx.2⟩) ?_
        · exact monoC (by rw [hN]; exact Set.subset_insert _ _) hx.1
        · rw [span_singleton_le_iff_mem]
          refine ⟨?_,cyc⟩
          rw [SetLike.mem_coe,chainsNew hN hc]
          exact sub_mem (Submodule.mem_sup_right (mem_span_singleton_self _)) (Submodule.mem_sup_left h)
    rw [new,finrank_sup_span_singleton fun g : _ ∈ Z R L false (n+1) => fresh ht h g.1] at a
    rw [ite_eq_left rfl]
    omega
  · rw [cyclesOther hN hc (by omega)] at a
    rw [ite_eq_right hn]
    omega

/-- Step 1, second case. If `∂t` is not a boundary of the old complex, there is no new cycle, and the
space of boundaries grows by one dimension. -/
lemma destroys (e : ∀ c ∈ C R L (m+1), diff R false (m+1) (basis R t) ≠ diff R false (m+1) c)
    (n : ℕ) : 0 < m ∧ betti R N n + (if n + 1 = m then 1 else 0) = betti R L n := by
  have pos : 0 < m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    exact e 0 (zero_mem _) (by simp [diff])
  have cyc : Z R N false (m+1) = Z R L false (m+1) := by
    apply le_antisymm
    · rintro x ⟨hx,hz⟩
      rw [SetLike.mem_coe,chainsNew hN hc] at hx
      obtain ⟨y,hy,z,hz',rfl⟩ := mem_sup.mp hx
      obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz'
      have hz : diff R false (m+1) (y + r • basis R t) = 0 := hz
      by_cases hr : r = 0
      · subst hr
        rw [zero_smul,add_zero] at hz ⊢
        exact ⟨hy,hz⟩
      · refine (e (-(r⁻¹ • y)) (neg_mem (smul_mem _ _ hy)) ?_).elim
        rw [map_add,map_smul] at hz
        rw [map_neg,map_smul,eq_neg_of_add_eq_zero_left hz,smul_neg,neg_neg,smul_smul,
          inv_mul_cancel₀ hr,one_smul]
    · exact fun x hx => ⟨monoC (by rw [hN]; exact Set.subset_insert _ _) hx.1,hx.2⟩
  have cyc' (k : ℕ) : Z R N false k = Z R L false k := by
    by_cases hk : k = m + 1
    · rw [hk,cyc]
    · exact cyclesOther hN hc hk
  refine ⟨pos,?_⟩
  have a := cycles (R := R) N n
  have b := cycles (R := R) L n
  rw [cyc'] at a
  by_cases hn : n + 1 = m
  · rw [hn,boundariesNew hN hc,finrank_sup_span_singleton] at a
    · rw [hn] at b
      rw [ite_eq_left hn]
      omega
    · rintro ⟨c,hc,g⟩
      exact e c hc g.symm
  · rw [boundariesOther hN hc hn] at a
    rw [ite_eq_right hn]
    omega

include ht in
/-- Step 1. One new simplex of dimension `m` either increases `b_m` by one or decreases `b_{m-1}` by
one, and all other dimensions stay the same. -/
theorem oneSimplex :
    (∀ n, betti R N n = betti R L n + if n = m then 1 else 0) ∨
    (0 < m ∧ ∀ n, betti R N n + (if n + 1 = m then 1 else 0) = betti R L n) := by
  by_cases h : ∃ c ∈ C R L (m+1), diff R false (m+1) (basis R t) = diff R false (m+1) c
  · obtain ⟨c,hc',e⟩ := h
    exact .inl (creates hN ht hc hc' e)
  · push Not at h
    exact .inr ⟨(destroys hN hc h 0).1,fun n => (destroys hN hc h n).2⟩

end Arche.Lessons.Morse.OneSimplex
