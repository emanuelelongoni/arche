import Arche.Lessons.GeoRiemannRoch.RiemannRoch

/-! Divisor side of Steps 4 to 6 of `geo.riemann-roch.jacobian.proof`. -/
open Module
open scoped Manifold
noncomputable section
namespace Arche.Lessons.Astra.GeoRiemannRochNMissingGeometry1.Jacobian
open Arche.Lessons.GeoRiemannRoch
open Shared Lift Mero Spaces RiemannRoch Canonical Arche.Lessons.GeoRiemannRoch.Finite

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

lemma list_points {n : ℕ} {D : X →₀ ℤ} (pos : 0 ≤ D) (hd : deg D = n) :
    ∃ p : Fin n → X, D = ∑ i, Finsupp.single (p i) 1 := by
  classical
  induction n generalizing D with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    by_contra ne
    have h : 0 < deg D := by
      apply Finset.sum_pos
      · intro x hx
        exact lt_of_le_of_ne (pos x) (Finsupp.mem_support_iff.mp hx).symm
      · exact Finsupp.support_nonempty_iff.mpr ne
    omega
  | succ n ih =>
    have ne : D ≠ 0 := by rintro rfl; simp [deg] at hd; omega
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr ne
    have h : 0 ≤ D - Finsupp.single x 1 := by
      apply sub_nonneg.mpr
      intro y
      by_cases e : y = x
      · subst y
        rw [Finsupp.single_eq_same]
        have a : 0 ≤ D x := pos x
        have b := Finsupp.mem_support_iff.mp hx
        omega
      · rw [Finsupp.single_eq_of_ne e]; exact pos y
    obtain ⟨p, hp⟩ := ih h (by rw [deg_sub, hd]; simp [deg])
    refine ⟨Fin.cons x p, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hp]; abel

variable
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Every degree-zero divisor is equivalent to a sum of g points minus g copies
of the base point. The meromorphic witness gives the precise principal shift. -/
theorem representatives (p₀ : X) (D : X →₀ ℤ) (hD : deg D = 0) :
    ∃ p : Fin (finrank ℂ (Ω X)) → X, ∃ s ∈ Mer X 0, s ≠ 0 ∧
      D + dv s = (∑ i, Finsupp.single (p i) 1) - Finsupp.single p₀ (finrank ℂ (Ω X) : ℤ) := by
  let A := D + Finsupp.single p₀ (finrank ℂ (Ω X) : ℤ)
  have da : deg A = finrank ℂ (Ω X) := by
    unfold A
    rw [deg_add, hD, zero_add, deg, Finsupp.sum_single_index rfl]
  obtain ⟨fd, lb⟩ := lower A
  have hr : 0 < finrank ℂ (L A) := by omega
  obtain ⟨⟨s, hs, o⟩, s0⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ)).1 hr
  have s0 : s ≠ 0 := fun k => s0 (Subtype.ext k)
  have pos : 0 ≤ A + dv s := fun x => by
    have := o x
    rw [dv_spec hs s0] at this
    have : -A x ≤ dv s x := by exact_mod_cast this
    simp; omega
  obtain ⟨p, hp⟩ := list_points pos (by rw [deg_add, da, deg_principal hs s0, add_zero])
  refine ⟨p, s, hs, s0, ?_⟩
  rw [← hp]; unfold A; abel

/-- For genus one, two individual points cannot differ by a principal divisor
unless they agree. Riemann–Roch gives the one-dimensional space directly. -/
theorem point_unique (hg : finrank ℂ (Ω X) = 1) (x y : X)
    (s : Chart X → ℂ → ℂ) (hs : s ∈ Mer X 0) (s0 : s ≠ 0)
    (e : dv s = Finsupp.single x 1 - Finsupp.single y 1) : x = y := by
  classical
  let D := Finsupp.single y (1:ℤ)
  have dD : deg D = 1 := by simp [D, deg]
  have fd := (lower D).1
  have r := ((riemann_roch X).2.2 D).2 (by omega)
  have hD : 0 ≤ D := by
    intro z; unfold D; rw [Finsupp.single_apply]; split_ifs <;> simp
  have sub : B 0 (0 : X →₀ ℤ) ≤ L D := fun t ht =>
    ⟨ht.1, fun z => le_trans (WithTop.coe_le_coe.2 (by simpa using hD z)) (ht.2 z)⟩
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by rw [const_rank]; omega)
  have sm : s ∈ L D := by
    refine ⟨hs, fun z => ?_⟩
    rw [dv_spec hs s0, e, sub_apply]
    apply WithTop.coe_le_coe.mpr
    unfold D
    have hz : 0 ≤ Finsupp.single x (1:ℤ) z := by
      rw [Finsupp.single_apply]; split_ifs <;> simp
    omega
  rw [← eq] at sm
  by_contra ne
  have a := sm.2 y
  rw [dv_spec hs s0, e, sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm ne)] at a
  have : (0:ℤ) ≤ 0 - 1 := WithTop.coe_le_coe.mp a
  omega

/-- A point specified by a chart and a coordinate in its target. -/
abbrev Coord (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  Σ e : Chart X, e.1.target

def ev (q : Coord X) : Ω X →ₗ[ℂ] ℂ where
  toFun w := w.1 q.1 q.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem cut {W Q : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (q₀ : Q) (f : Q → W →ₗ[ℂ] ℂ) (sep : ∀ w : W, w ≠ 0 → ∃ q, f q w ≠ 0) :
    ∃ q : Fin (finrank ℂ W) → Q, ∀ w : W, (∀ i, f (q i) w = 0) → w = 0 := by
  classical
  have key (n : ℕ) (V : Submodule ℂ W) (hn : finrank ℂ V ≤ n) :
      ∃ q : Fin n → Q, ∀ w ∈ V, (∀ i, f (q i) w = 0) → w = 0 := by
    induction n generalizing V with
    | zero =>
      refine ⟨Fin.elim0, fun w hw _ => ?_⟩
      by_contra nw
      have : 0 < finrank ℂ V := (finrank_pos_iff_exists_ne_zero (R := ℂ)).2
        ⟨⟨w, hw⟩, fun e => nw (congrArg (fun u : V => u.val) e)⟩
      omega
    | succ n ih =>
      by_cases h : ∀ w ∈ V, w = 0
      · exact ⟨fun _ => q₀, fun w hw _ => h w hw⟩
      push Not at h
      obtain ⟨w, hw, nw⟩ := h
      obtain ⟨q, hq⟩ := sep w nw
      have lt : V ⊓ LinearMap.ker (f q) < V :=
        lt_of_le_not_ge inf_le_left fun le => hq ((le hw).2)
      have dim := Submodule.finrank_lt_finrank_of_lt lt
      obtain ⟨p, hp⟩ := ih (V ⊓ LinearMap.ker (f q)) (by omega)
      refine ⟨Fin.cons q p, fun v hv hv' => hp v ⟨hv, ?_⟩ ?_⟩
      · change f q v = 0; simpa using hv' 0
      · intro i; simpa using hv' i.succ
  obtain ⟨q, h⟩ := key (finrank ℂ W) ⊤ (by simp)
  exact ⟨q, fun w => h w (Submodule.mem_top)⟩

/-- Step 4. Successively cut down the space by a kernel of evaluation. -/
theorem separating : ∃ q : Fin (finrank ℂ (Ω X)) → Coord X,
    ∀ w : Ω X, (∀ i, ev (q i) w = 0) → w = 0 := by
  classical
  have fd : FiniteDimensional ℂ (Ω X) := by
    have := fin_I (0 : X →₀ ℤ)
    rwa [I', neg_zero, omega_eq] at this
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply cut ⟨ph x, pt x, pt_mem x⟩ ev
  intro w nw
  by_contra! all
  apply nw
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ e.1.target
  · exact all ⟨e, z, hz⟩
  · exact w.2.2.2 e z hz

/-- The square evaluation map is invertible. -/
theorem coordinates : ∃ q : Fin (finrank ℂ (Ω X)) → Coord X,
    ∃ e : Ω X ≃ₗ[ℂ] (Fin (finrank ℂ (Ω X)) → ℂ), ∀ w i, e w i = ev (q i) w := by
  have fd : FiniteDimensional ℂ (Ω X) := by
    have := fin_I (0 : X →₀ ℤ)
    rwa [I', neg_zero, omega_eq] at this
  obtain ⟨q, h⟩ := separating (X := X)
  let f := LinearMap.pi fun i => ev (q i)
  have inj : Function.Injective f := by
    intro u v eq
    apply sub_eq_zero.mp
    apply h
    intro i
    rw [map_sub, sub_eq_zero]
    exact congrFun eq i
  exact ⟨q, f.linearEquivOfInjective inj (by simp), fun _ _ => rfl⟩

end Arche.Lessons.Astra.GeoRiemannRochNMissingGeometry1.Jacobian
