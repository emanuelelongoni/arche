import Mathlib
import Arche.Lessons.Packing.Density

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped Pointwise Real
namespace Arche.Lessons.Packing.FalseLattice
open Density
variable {n : ℕ}

lemma unitCount [NeZero n] (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Tendsto (fun k : ℕ => ratio (L : Set (Space n)) k) atTop (𝓝 (V n / ZLattice.covolume L)) := by
  have t := ZLattice.covolume.tendsto_card_div_pow' L
    (isBounded_closedBall (x := (0 : Space n)) (r := 1)) measurableSet_closedBall
    (measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere _ _ _))
  rw [vol _ zero_le_one, one_pow, one_mul] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h : (0:ℝ) < k := by exact_mod_cast hk
  simp only [ratio,finrank_euclideanSpace,Fintype.card_fin,← Nat.card_coe_set_eq]
  congr 2
  apply Nat.card_congr
  refine (Equiv.smulRight h.ne').subtypeEquiv ?_
  intro x
  change x ∈ closedBall 0 1 ∩ (k:ℝ)⁻¹ • (L : Set _) ↔ (k:ℝ) • x ∈ cut (L : Set (Space n)) k
  rw [mem_inter_iff, mem_inv_smul_set_iff₀ h.ne', cut, mem_inter_iff, and_comm,
    mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right, norm_smul,
    Real.norm_of_nonneg h.le, mul_le_iff_le_one_right h]

lemma shifted [NeZero n] (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (c : ℝ) :
    Tendsto (fun R : ℝ => ((cut (L : Set (Space n)) ⌊R+c⌋₊).ncard : ℝ)/R^n)
      atTop (𝓝 (V n / ZLattice.covolume L)) := by
  have ht : Tendsto (fun R : ℝ => ⌊R+c⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have aux (a : ℝ) : Tendsto (fun R : ℝ => 1+a/R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := a)).div_atTop tendsto_id)
  have ht' : Tendsto (fun R : ℝ => (⌊R+c⌋₊:ℝ)/R) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux (c-1)) (aux c)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      field_simp
      linarith [Nat.lt_floor_add_one (R+c)]
    · filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (-c)] with R hR h
      field_simp
      linarith [Nat.floor_le (show 0 ≤ R+c by linarith)]
  have t := ((unitCount L).comp ht).mul (ht'.pow n)
  rw [one_pow,mul_one] at t
  refine t.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with R hr
  have h : (0:ℝ) < ⌊R+c⌋₊ := by exact_mod_cast hr
  simp only [Function.comp_apply,ratio,div_pow]
  field_simp

abbrev E := Space 3
def a := Real.sqrt 3
def d := Real.sqrt (8/3)
def q : E := !₂[1,1/a,d]
def v : Fin 3 → E := ![!₂[2,0,0],!₂[1,a,0],!₂[0,0,2*d]]
def e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

lemma det : e.det v = 4*a*d := by
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply, e, v]
  ring

def basis : Module.Basis (Fin 3) ℝ E :=
  let h := (e.is_basis_iff_det (v := v)).mpr (by rw [det,isUnit_iff_ne_zero]; unfold a d; positivity)
  Module.Basis.mk h.1 h.2.ge

abbrev L := Submodule.span ℤ (range basis)

lemma bv : ⇑basis = v := by simp [basis,Module.Basis.coe_mk]

lemma covol : ZLattice.covolume L = 4*a*d := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume (basis.restrictScalars ℤ) e]
  have he : volume.real (ZSpan.fundamentalDomain e) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e volume)]
    simp [e, OrthonormalBasis.volume_parallelepiped]
  rw [he,mul_one,show Subtype.val ∘ ⇑(basis.restrictScalars ℤ) = v from
    funext fun i => (basis.restrictScalars_apply ℤ i).trans (congrFun bv i),det,abs_of_pos (by unfold a d; positivity)]

lemma coords {x : E} (hx : x ∈ L) :
    ∃ i j k : ℤ, x = !₂[2*(i:ℝ)+j,a*j,2*d*k] := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  refine ⟨c 0,c 1,c 2,?_⟩
  rw [bv]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_succ,v,← Int.cast_smul_eq_zsmul ℝ] <;> ring

lemma asq : a^2 = 3 := Real.sq_sqrt (by norm_num)
lemma dsq : d^2 = 8/3 := Real.sq_sqrt (by norm_num)
lemma apos : 0 < a := by unfold a; positivity
lemma dpos : 0 < d := by unfold d; positivity

lemma short {x : E} (hx : x ∈ L) (hne : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨i,j,k,rfl⟩ := coords hx
  have hn : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 := by
    by_contra! h
    apply hne
    ext l
    fin_cases l <;> simp [h.1,h.2.1,h.2.2]
  have low : 1 ≤ i^2+i*j+j^2+k^2 := by
    rcases hn with hi|hj|hk
    · nlinarith [sq_pos_of_ne_zero hi,sq_nonneg (i+j),sq_nonneg j,sq_nonneg k]
    · nlinarith [sq_pos_of_ne_zero hj,sq_nonneg (i+j),sq_nonneg i,sq_nonneg k]
    · nlinarith [sq_pos_of_ne_zero hk,sq_nonneg (i+j),sq_nonneg i,sq_nonneg j]
  have H : (1:ℝ) ≤ (i:ℝ)^2+i*j+(j:ℝ)^2+(k:ℝ)^2 := by exact_mod_cast low
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  nlinarith [congrArg (· * (j:ℝ)^2) asq, congrArg (· * (k:ℝ)^2) dsq, sq_nonneg (k:ℝ)]

lemma across {x : E} (hx : x ∈ L) : 2 ≤ ‖x+q‖ := by
  obtain ⟨i,j,k,rfl⟩ := coords hx
  have low : 0 ≤ i^2+i*j+j^2+i+j := by
    nlinarith [sq_nonneg (2*i+j+1),sq_nonneg (3*j+1)]
  have H : (0:ℝ) ≤ (i:ℝ)^2+i*j+(j:ℝ)^2+i+j := by exact_mod_cast low
  have vz : (1:ℝ) ≤ (2*(k:ℝ)+1)^2 := by
    exact_mod_cast (show 1 ≤ (2*k+1)^2 from by
      have : 2*k+1 ≠ 0 := by omega
      have := sq_pos_of_ne_zero this; omega)
  have h : 1/a = a/3 := by field_simp [apos.ne']; nlinarith [asq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,q,h]
  nlinarith [congrArg (· * ((j:ℝ)+1/3)^2) asq, congrArg (· * (2*(k:ℝ)+1)^2) dsq]

def A : Set E := L
def B := (· + q) '' A
def P := A ∪ B

lemma cross {x y : E} (hx : x ∈ A) (hy : y ∈ B) : 2 ≤ dist y x := by
  obtain ⟨z,hz,rfl⟩ := hy
  rw [dist_eq_norm,show z+q-x = z-x+q by abel]
  exact across (L.sub_mem hz hx)

lemma pack : Packing P := by
  rintro x (hx|hx) y (hy|hy) hn
  · rw [dist_eq_norm]
    exact short (L.sub_mem hx hy) (sub_ne_zero.mpr hn)
  · rw [dist_comm]; exact cross hx hy
  · exact cross hy hx
  · obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨w,hw,rfl⟩ := hy
    rw [dist_add_right,dist_eq_norm]
    exact short (L.sub_mem hu hw) (sub_ne_zero.mpr fun h => hn (by rw [h]))

lemma no_double : q+q ∉ P := by
  have h (x : E) (hx : x ∈ A) (t : ℤ) (ht : x 1 = t/a) : 3 ∣ t := by
    obtain ⟨i,j,k,rfl⟩ := coords hx
    change a*j = t/a at ht
    rw [eq_div_iff apos.ne'] at ht
    refine ⟨j,?_⟩
    exact_mod_cast (show (t:ℝ) = 3*j by nlinarith [congrArg (· * (j:ℝ)) asq])
  rintro (ha|hb)
  · exact (by decide : ¬ (3:ℤ) ∣ 2) (h _ ha 2 (by simp [q]; ring))
  · obtain ⟨x,hx,he⟩ := hb
    rw [add_right_cancel he] at hx
    exact (by decide : ¬ (3:ℤ) ∣ 1) (h _ hx 1 (by simp [q]))

lemma translate (z : E) (hz : (· + z) '' A ⊆ P) :
    Tendsto (ratio ((· + z) '' A)) atTop (𝓝 (V 3 / ZLattice.covolume L)) := by
  have ha : Packing A := fun _ hx _ hy => pack (Or.inl hx) (Or.inl hy)
  have ht : Packing ((· + z) '' A) := fun _ hx _ hy => pack (hz hx) (hz hy)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shifted L (-‖z‖)) (shifted L (‖z‖+1))
  · filter_upwards [eventually_ge_atTop ‖z‖] with R hr
    apply div_le_div_of_nonneg_right _ (pow_nonneg ((norm_nonneg _).trans hr) _)
    apply Nat.cast_le.mpr
    rw [← ncard_image_of_injective (cut (L : Set E) _) (show Function.Injective (· + z) from fun _ _ h => add_right_cancel h)]
    apply ncard_le_ncard _ (finite_cut ht R)
    rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rw [mem_closedBall,dist_zero_right] at h ⊢
    linarith [norm_add_le x z, Nat.floor_le (show 0 ≤ R + -‖z‖ by linarith)]
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
    apply div_le_div_of_nonneg_right _ (pow_nonneg hr _)
    apply Nat.cast_le.mpr
    rw [← ncard_image_of_injective (cut (L : Set E) _) (show Function.Injective (· + z) from fun _ _ h => add_right_cancel h)]
    apply ncard_le_ncard _ ((finite_cut ha _).image _)
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right] at h ⊢
    linarith [norm_sub_le (x+z) z, add_sub_cancel_right x z ▸ norm_sub_le (x+z) z,
      Nat.lt_floor_add_one (R + (‖z‖+1))]

lemma density : upperDensity P = π / Real.sqrt 18 := by
  have t : Tendsto (ratio A) atTop (𝓝 (V 3 / ZLattice.covolume L)) := by
    simpa using translate 0 (by simp [P])
  have ht := t.add (translate q subset_union_right)
  have he : ratio P = fun R => ratio A R + ratio B R := by
    funext R
    have hd : Disjoint (cut A R) (cut B R) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have := cross hx.1 hy.1
      rw [dist_self] at this
      norm_num at this
    have hf := finite_cut pack R
    rw [ratio,show cut P R = cut A R ∪ cut B R from union_inter_distrib_right _ _ _,
      ncard_union_eq hd (hf.subset fun _ h => ⟨Or.inl h.1,h.2⟩)
        (hf.subset fun _ h => ⟨Or.inr h.1,h.2⟩), Nat.cast_add, add_div]
    rfl
  rw [upperDensity,he,B,ht.limsup_eq,covol]
  have hv : V 3 = π*4/3 := by
    rw [← one_mul (V 3), ← one_pow 3 (M := ℝ), ← vol (0:E) zero_le_one,
      measureReal_def, EuclideanSpace.volume_closedBall_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  have heq : Real.sqrt 18 = 3*a*d/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by have := apos; have := dpos; positivity)).mpr
    rw [div_pow,mul_pow,mul_pow,asq,dsq]
    norm_num
  rw [hv,heq]
  field_simp [apos.ne',dpos.ne']
  ring

/-- geo.packing.false-lattice.witness. The odd layers are the translate by q. -/
theorem witness :
    ∃ S : Set E, Packing S ∧ upperDensity S = π / Real.sqrt 18 ∧ (0:E) ∈ S ∧
      ¬ ∃ M : Submodule ℤ E, (M : Set E) = S := by
  refine ⟨P,pack,density,Or.inl L.zero_mem,?_⟩
  rintro ⟨M,hM⟩
  have hq : q ∈ M := by
    change q ∈ (M : Set E)
    rw [hM]
    exact Or.inr ⟨0,L.zero_mem,zero_add _⟩
  apply no_double
  rw [← hM]
  exact M.add_mem hq hq

end Arche.Lessons.Packing.FalseLattice
