import Arche.Lessons.Astra.GeoEight3.Volume

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoEight3.Witness
noncomputable section

open Set Filter Topology Real Arche.Lessons.Packing.Density Shared
open Arche.Lessons.ModularForms.E8

lemma pack : Packing L := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  have hn : x - y ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
  have h : E (x-y : Space 8) := latticeGroup.sub_mem (show x.ofLp ∈ latticeGroup from hx)
    (show y.ofLp ∈ latticeGroup from hy)
  obtain ⟨k,hk⟩ := evenE h
  have e : ‖x-y‖^2 = 2 * (k:ℝ) := by
    simpa [EuclideanSpace.norm_sq_eq, dotProduct, ← sq, sq_abs,
      Real.norm_eq_abs] using hk
  have kp : (0:ℝ) < k := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hn)]
  have k1 : (1:ℝ) ≤ k := by
    have t : (0:ℤ) < k := by exact_mod_cast kp
    exact_mod_cast (show (1:ℤ) ≤ k by omega)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _)]
  have a : √2 ≤ ‖x-y‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,by linarith⟩
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

lemma counts {Q : Set (Space 8)} (sub : Q ⊆ L) (R : ℝ) :
    (cut (L \ Q) R).ncard + (cut Q R).ncard = (cut L R).ncard := by
  rw [show cut (L \ Q) R = cut L R \ cut Q R by unfold cut; grind]
  exact ncard_sdiff_add_ncard_of_subset (fun _ hx => ⟨sub hx.1,hx.2⟩) (finite_cut pack R)

lemma below (P : Set (Space 8)) : IsCoboundedUnder (· ≤ ·) atTop (ratio P) := by
  refine isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  unfold ratio
  positivity

theorem sparse {Q : Set (Space 8)} (sub : Q ⊆ L) (h : Tendsto (ratio Q) atTop (𝓝 0)) :
    Packing (L \ Q) ∧ upperDensity (L \ Q) = upperDensity L := by
  have hp : Packing (L \ Q) := pack.mono Set.sdiff_subset
  have eq (R : ℝ) : ratio L R = ratio (L \ Q) R + ratio Q R := by
    unfold ratio
    rw [← add_div, ← Nat.cast_add, counts sub]
  refine ⟨hp, le_antisymm (limsup_le_limsup ?_ (below _) (ratio_bound pack)) ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [eq]
    exact le_add_of_nonneg_right (by unfold ratio; positivity)
  apply (limsup_le_iff (below L) (ratio_bound pack)).2
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  filter_upwards [eventually_lt_of_limsup_lt ha (ratio_bound hp),
    h.eventually_lt_const (sub_pos.mpr hab)] with R h₁ h₂
  rw [eq]
  linarith

lemma nonzero : ∃ p ∈ L, p ≠ 0 := by
  let x : Space 8 := WithLp.toLp 2 (fun _ => 1)
  have ex : E x := ⟨Or.inl (fun _ => ⟨1,by simp [x]⟩),4,by norm_num [x]⟩
  refine ⟨√2 • x,⟨x,ex,rfl⟩,smul_ne_zero (by positivity) ?_⟩
  intro e
  have := congrArg (fun y : Space 8 => y 0) e
  simp [x] at this

theorem deletion (p : Space 8) (hp : p ∈ L) (hn : p ≠ 0) :
    let P := L \ {p}
    Packing P ∧ 0 ∈ P ∧ -p ∈ P ∧ -(-p) ∉ P ∧
    (∀ M : AddSubgroup (Space 8), P ≠ (M : Set (Space 8))) ∧
    (∀ R : ℝ, 0 < R → (cut P R).ncard = (cut L R).ncard ∨
      (cut P R).ncard + 1 = (cut L R).ncard) ∧
    Tendsto (fun R => ratio L R - ratio P R) atTop (𝓝 0) ∧
    upperDensity P = upperDensity L := by
  let P := L \ {p}
  have sub : ({p} : Set (Space 8)) ⊆ L := singleton_subset_iff.mpr hp
  have c (R : ℝ) : (cut P R).ncard + (cut {p} R).ncard = (cut L R).ncard := counts sub R
  have one (R : ℝ) (hr : ‖p‖ ≤ R) : (cut {p} R).ncard = 1 := by
    rw [cut, inter_eq_left.mpr (singleton_subset_iff.mpr (by simpa using hr)),ncard_singleton]
  have lim : Tendsto (ratio ({p} : Set (Space 8))) atTop (𝓝 0) := by
    have t : Tendsto (fun R : ℝ => 1 / R^8) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    apply t.congr'
    filter_upwards [eventually_ge_atTop ‖p‖] with R hr
    simp [ratio,one R hr]
  have neg : -p ∈ P := by
    refine ⟨?_,fun e => hn (by
      change -p = p at e
      ext i
      exact neg_eq_self.mp (congrArg (fun y : Space 8 => y i) e))⟩
    obtain ⟨x,hx,rfl⟩ := hp
    exact ⟨-x,latticeGroup.neg_mem (show x.ofLp ∈ latticeGroup from hx),smul_neg _ _⟩
  have miss : -(-p) ∉ P := by simp [P]
  refine ⟨(sparse sub lim).1,⟨⟨0,latticeGroup.zero_mem,smul_zero _⟩,hn.symm⟩,
    neg,miss,?_,?_,?_,(sparse sub lim).2⟩
  · intro M e
    change P = _ at e
    rw [e] at neg miss
    exact miss (M.neg_mem neg)
  · intro R _
    have b : (cut ({p} : Set (Space 8)) R).ncard ≤ 1 :=
      by simpa using ncard_le_ncard (show cut {p} R ⊆ {p} from inter_subset_left) (finite_singleton p)
    change (cut P R).ncard = _ ∨ (cut P R).ncard + 1 = _
    have := c R
    omega
  · apply lim.congr
    intro R
    change ratio _ R = ratio L R - ratio P R
    rw [eq_sub_iff_add_eq,add_comm]
    unfold ratio
    rw [← add_div, ← Nat.cast_add,c]

/-- An explicit infinite deletion: all strictly positive multiples of one centre. -/
lemma many : ∃ Q ⊆ L, Q.Infinite ∧ Tendsto (ratio Q) atTop (𝓝 0) := by
  obtain ⟨p,hp,hn⟩ := nonzero
  let f (n : ℕ) := (n+1) • p
  have nrm (n : ℕ) : ‖f n‖ = ((n:ℝ)+1) * ‖p‖ := by
    rw [show f n = (n+1) • p from rfl, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    push_cast
    rfl
  have two : 2 ≤ ‖p‖ := by
    simpa using pack hp (show 0 ∈ L from ⟨0,latticeGroup.zero_mem,smul_zero _⟩) hn
  refine ⟨range f,?_,infinite_range_of_injective ?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hp
    exact ⟨(n+1) • x,latticeGroup.nsmul_mem (show x.ofLp ∈ latticeGroup from hx) (n+1),
      smul_comm _ _ _⟩
  · intro i j e
    have a := congrArg norm e
    rw [nrm,nrm] at a
    exact_mod_cast add_right_cancel (mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) a)
  have t : Tendsto (fun R : ℝ => 1/R^7) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    unfold ratio
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have sub : cut (range f) R ⊆ f '' Iio ⌊R⌋₊ := by
    rintro _ ⟨⟨n,rfl⟩,h⟩
    have a : ((n:ℝ)+1) * ‖p‖ ≤ R := by simpa [nrm] using h
    refine ⟨n,Nat.le_floor ?_,rfl⟩
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have b := (ncard_le_ncard sub ((finite_Iio _).image f)).trans ncard_image_le
  simp at b
  have c := (Nat.cast_le (α := ℝ) |>.mpr b).trans (Nat.floor_le (by linarith : 0 ≤ R))
  calc ratio (range f) R
    _ ≤ R / R^8 := div_le_div_of_nonneg_right c (by positivity)
    _ = 1 / R^7 := by
      have : 0 < R := by linarith
      field_simp

theorem certificate :
    Packing L ∧ upperDensity L = π ^ 4 / 384 ∧
    (∃ p ∈ L, p ≠ 0) ∧
    (∀ p ∈ L, p ≠ 0 →
      let P := L \ {p}
      Packing P ∧ 0 ∈ P ∧ -p ∈ P ∧ -(-p) ∉ P ∧
      (∀ M : AddSubgroup (Space 8), P ≠ (M : Set (Space 8))) ∧
      (∀ R : ℝ, 0 < R → (cut P R).ncard = (cut L R).ncard ∨
        (cut P R).ncard + 1 = (cut L R).ncard) ∧
      Tendsto (fun R => ratio L R - ratio P R) atTop (𝓝 0) ∧
      upperDensity P = π ^ 4 / 384) ∧
    (∃ Q ⊆ L, Q.Infinite ∧ Tendsto (ratio Q) atTop (𝓝 0)) ∧
    ∀ Q ⊆ L, Tendsto (ratio Q) atTop (𝓝 0) →
      Packing (L \ Q) ∧ upperDensity (L \ Q) = π ^ 4 / 384 := by
  refine ⟨pack,Volume.density,nonzero,?_,many,?_⟩
  · intro p hp hn
    simpa only [Volume.density] using deletion p hp hn
  · intro Q hQ h
    simpa only [Volume.density] using sparse hQ h

end
end Arche.Lessons.Astra.GeoEight3.Witness
