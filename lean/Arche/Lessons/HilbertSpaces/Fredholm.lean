import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.Fredholm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

def CompactSeq (T : H →ₗ[𝕜] H) : Prop :=
  ∀ (u : ℕ → H) (C : ℝ), (∀ n, ‖u n‖ ≤ C) →
    ∃ z : H, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => T (u (d n))) atTop (𝓝 z)

private theorem approximate (T : H →L[𝕜] H) (hc : CompactSeq T.toLinearMap)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ F : H →L[𝕜] H, FiniteDimensional 𝕜 (LinearMap.range F.toLinearMap) ∧ ‖T-F‖ ≤ ε := by
  have net : ∃ s : Set H, s.Finite ∧ ∀ x : H, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖T x-y‖ ≤ ε := by
    by_contra! h
    obtain ⟨u,hu⟩ := Set.seq_of_forall_finite_exists
      (P := fun x s => ‖x‖ ≤ 1 ∧ ∀ y ∈ s, ε < ‖T x - T y‖) (by
        intro s hs
        obtain ⟨x,hx,hx'⟩ := h (T '' s) (hs.image T)
        exact ⟨x,hx,fun y hy => hx' _ ⟨y,hy,rfl⟩⟩)
    obtain ⟨z,d,hd,hz⟩ := hc u 1 (fun n => (hu n).1)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq ε hp
    have t := hN (N+1) N.le_succ N le_rfl
    rw [dist_eq_norm_sub] at t
    exact (hu (d (N+1))).2 _ ⟨d N,hd N.lt_succ_self,rfl⟩ |>.not_ge t.le
  obtain ⟨s,hs,h⟩ := net
  let W := span 𝕜 s
  let : FiniteDimensional 𝕜 W := Module.Finite.span_of_finite 𝕜 hs
  let F := W.starProjection.comp T
  refine ⟨F,?_,ContinuousLinearMap.opNorm_le_of_unit_norm hp.le ?_⟩
  · have leW : LinearMap.range F.toLinearMap ≤ W := by
      rintro _ ⟨x,rfl⟩
      exact (W.orthogonalProjectionOnto (T x)).property
    exact Module.Finite.of_injective (inclusion leW) (inclusion_injective leW)
  · intro x hx
    obtain ⟨y,hy,b⟩ := h x hx.le
    change ‖T x - W.starProjection (T x)‖ ≤ ε
    rw [starProjection_minimal]
    exact (ciInf_le (show BddBelow (Set.range fun z : W => ‖T x - (z : H)‖) from ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) (⟨y,subset_span hy⟩ : W)).trans b


private theorem finiteCase (G : H →L[𝕜] H)
    (hf : FiniteDimensional 𝕜 (LinearMap.range G.toLinearMap)) :
    FiniteDimensional 𝕜 (LinearMap.ker (1-G).toLinearMap) ∧
    (Function.Injective ⇑(1-G) → ∃ A : H → H, Continuous A ∧ Function.RightInverse A ⇑(1-G)) ∧
    (Function.Surjective ⇑(1-G) → Function.Injective ⇑(1-G)) := by
  let W := LinearMap.range G.toLinearMap
  let D := (1-G).toLinearMap
  have inside (x : H) (h : D x ∈ W) : x ∈ W := by
    have e : x = D x + G x := (sub_add_cancel x (G x)).symm
    rw [e]
    exact W.add_mem h ⟨x,rfl⟩
  have hk : LinearMap.ker D ≤ W := by
    intro x hx
    apply inside
    rw [LinearMap.mem_ker.mp hx]
    exact W.zero_mem
  have stable : ∀ x ∈ W, D x ∈ W := fun x hx => W.sub_mem hx ⟨x,rfl⟩
  let B : W →ₗ[𝕜] W := D.restrict stable
  refine ⟨Module.Finite.of_injective (inclusion hk) (inclusion_injective hk),?_,?_⟩
  · intro hi
    have bi : Function.Injective B := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
    let E := LinearEquiv.ofBijective B ⟨bi,LinearMap.injective_iff_surjective.mp bi⟩
    let g : H → W := fun x => ⟨G x,x,rfl⟩
    have cg : Continuous g := G.continuous.subtype_mk _
    refine ⟨fun y => y + (E.symm (g y) : H), continuous_id.add
      (continuous_subtypeVal.comp (E.symm.toLinearMap.continuous_of_finiteDimensional.comp cg)),?_⟩
    intro y
    have e : D (E.symm (g y)) = G y := congrArg Subtype.val (E.apply_symm_apply (g y))
    change D (y + (E.symm (g y) : H)) = y
    rw [map_add,e]
    exact sub_add_cancel _ _
  · intro hs
    have bs : Function.Surjective B := by
      intro w
      obtain ⟨x,hx⟩ := hs w
      exact ⟨⟨x,inside x (show D x ∈ W from hx.symm ▸ w.property)⟩,Subtype.ext hx⟩
    have bi := LinearMap.injective_iff_surjective.mpr bs
    intro x y e
    have hz : D (x-y) = 0 := (map_sub D x y).trans (sub_eq_zero.mpr e)
    let w : W := ⟨x-y,hk (LinearMap.mem_ker.mpr hz)⟩
    have hw : w = 0 := bi (by rw [map_zero]; exact Subtype.ext hz)
    exact sub_eq_zero.mp (congrArg Subtype.val hw)

/-- ana.hilbert.fredholm.proof. Factor through a perturbation of the identity and
solve on the finite-dimensional range. -/
theorem fredholm [CompleteSpace H] (T : H →L[𝕜] H) (hc : CompactSeq T.toLinearMap) :
    FiniteDimensional 𝕜 (LinearMap.ker (1-T).toLinearMap) ∧
    (Function.Injective ⇑(1-T) → Function.Bijective ⇑(1-T) ∧
      ∃ A : H →L[𝕜] H, Function.LeftInverse A ⇑(1-T) ∧ Function.RightInverse A ⇑(1-T)) ∧
    (Function.Surjective ⇑(1-T) → Function.Injective ⇑(1-T)) ∧
    ((∀ y : H, ∃! x, x - T x = y) ∨ ∃ x : H, x ≠ 0 ∧ x - T x = 0) := by
  obtain ⟨F,hF,h⟩ := approximate T hc (1/2) (by norm_num)
  let R := Units.oneSub (T-F) (h.trans_lt (by norm_num))
  let P : H →L[𝕜] H := R
  let Q : H →L[𝕜] H := ↑R⁻¹
  have pq (x : H) : P (Q x) = x := DFunLike.congr_fun R.mul_inv x
  have qp (x : H) : Q (P x) = x := DFunLike.congr_fun R.inv_mul x
  let G := Q.comp F
  have factor (x : H) : (1-T) x = P ((1-G) x) := by
    change x - T x = P (x - Q (F x))
    rw [map_sub,pq]
    change x - T x = x - (T x - F x) - F x
    abel
  have fg : FiniteDimensional 𝕜 (LinearMap.range G.toLinearMap) := by
    change FiniteDimensional 𝕜 (LinearMap.range (Q.toLinearMap.comp F.toLinearMap))
    rw [LinearMap.range_comp]
    infer_instance
  obtain ⟨fk,inj,sur⟩ := finiteCase G fg
  have pinj : Function.Injective P := Function.LeftInverse.injective qp
  have ke : LinearMap.ker (1-T).toLinearMap = LinearMap.ker (1-G).toLinearMap := by
    ext x
    change (1-T) x = 0 ↔ (1-G) x = 0
    rw [factor,← map_zero P,pinj.eq_iff,map_zero]
  have solve (hi : Function.Injective ⇑(1-T)) :
      ∃ A : H → H, Continuous A ∧ Function.RightInverse A ⇑(1-T) := by
    obtain ⟨B,hB,e⟩ := inj (fun x y eq => hi (by rw [factor,factor,eq]))
    refine ⟨B ∘ Q,hB.comp Q.continuous,fun y => ?_⟩
    rw [factor,Function.comp_apply,e (Q y),pq]
  refine ⟨ke.symm ▸ fk,fun hi => ?_,fun hs => ?_,?_⟩
  · obtain ⟨A,hA,e⟩ := solve hi
    let B : H →L[𝕜] H :=
      { toFun := A
        map_add' := fun x y => hi (by rw [map_add,e x,e y,e (x+y)])
        map_smul' := fun r x => hi (by simp only [RingHom.id_apply,map_smul,e x,e (r • x)])
        cont := hA }
    exact ⟨⟨hi,e.surjective⟩,B,fun x => hi (e _),e⟩
  · have i := sur (by
      intro y
      obtain ⟨x,hx⟩ := hs (P y)
      rw [factor] at hx
      exact ⟨x,pinj hx⟩)
    intro x y e
    rw [factor,factor] at e
    exact i (pinj e)
  · by_cases hi : Function.Injective ⇑(1-T)
    · obtain ⟨A,_,e⟩ := solve hi
      exact Or.inl fun y => ⟨A y,e y,fun z hz => hi (hz.trans (e y).symm)⟩
    · unfold Function.Injective at hi
      push Not at hi
      obtain ⟨x,y,hxy,ne⟩ := hi
      exact Or.inr ⟨x-y,sub_ne_zero.mpr ne,(map_sub (1-T) x y).trans (sub_eq_zero.mpr hxy)⟩

end Arche.Lessons.HilbertSpaces.Fredholm
