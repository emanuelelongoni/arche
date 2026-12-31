import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
import Arche.Lessons.Potential.Disc

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Thick
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

lemma contains_disc (hK : IsCompact K) (hr : 0 < r) (sub : closedBall a r ⊆ K) :
    0 < capacityOf K := by
  let S := {z : ℂ | ‖z‖ ≤ r}
  have h : cap S = r := ((Disc.disc hr).2 _ (Disc.unifUniform hr)).2.1
  have ne : S.Nonempty := ⟨0,by simpa [S] using hr.le⟩
  have e : sim (C a) 1 '' S ⊆ car K := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_car.mpr
    apply sub
    rw [mem_closedBall,← C.dist_map,C.apply_symm_apply,dist_eq_norm]
    simpa [sim] using (show ‖y‖ ≤ r from hy)
  have he := capMono (car_comp hK) (ne.image _) e
  rw [capSim (Disc.discCompact _) ne _ zero_lt_one,h,one_mul] at he
  exact hr.trans_le he

def width (n : ℕ) := 1/((n:ℝ)+1)
def thick (K : Set X) (n : ℕ) := cthickening (width n) K

lemma pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma smaller (K : Set X) : Antitone (thick K) := by
  refine fun i j h => cthickening_mono ?_ _
  unfold width
  gcongr

lemma inside (K : Set X) (n : ℕ) : K ⊆ interior (thick K n) :=
  subset_trans (self_subset_thickening (pos n) _)
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)

lemma large (hK : IsCompact K) (ne : K.Nonempty) (n : ℕ) :
    0 < capacityOf (thick K n) := by
  obtain ⟨a,ha⟩ := ne
  exact contains_disc hK.cthickening (pos n) (a := a)
    (fun x hx => mem_cthickening_of_dist_le x a _ K ha hx)

lemma eventually_sub (hK : IsCompact K) (ho : IsOpen U) (s : K ⊆ U) :
    ∀ᶠ n in atTop, thick K n ⊆ U := by
  obtain ⟨r,hr,h⟩ := hK.exists_cthickening_subset_open ho s
  have w : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [w.eventually_le_const hr] with n hn using (cthickening_mono hn K).trans h

lemma inter (hK : IsCompact K) (x : X) (h : ∀ n, x ∈ thick K n) : x ∈ K := by
  by_contra e
  obtain ⟨n,hn⟩ := (eventually_sub hK isOpen_compl_singleton (subset_compl_singleton_iff.mpr e)).exists
  exact hn (h n) rfl

lemma support_limit {S : Set ℂ} {m : ℕ → ProbabilityMeasure S} {p : ProbabilityMeasure S}
    (l : Tendsto m atTop (𝓝 p)) {A : Set ℂ} (ha : IsClosed A)
    (hm : ∀ᶠ n in atTop, OnSet A (out (m n))) : OnSet A (out p) := by
  have ho : IsOpen ((Subtype.val : S → ℂ) ⁻¹' Aᶜ) :=
    ha.isOpen_compl.preimage continuous_subtypeVal
  have e := ProbabilityMeasure.le_liminf_measure_open_of_tendsto l ho
  have z : Tendsto (fun n => (m n : Measure S) (Subtype.val ⁻¹' Aᶜ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm] with n hn
    rw [OnSet,out,Measure.map_apply measurable_subtypeVal ha.measurableSet.compl] at hn
    exact hn.symm
  rw [z.liminf_eq] at e
  rw [OnSet,out,Measure.map_apply measurable_subtypeVal ha.measurableSet.compl]
  exact nonpos_iff_eq_zero.mp e

lemma full (hK : IsCompact K) (ne : K.Nonempty) (z : capacityOf K = 0) : V (car K) = ⊤ := by
  by_contra e
  have h : 0 < capacityOf K := (capPos (car_comp hK) (car_ne ne)).mpr e
  exact h.ne' z

/-- Step 2. Bounded energy along the nested neighbourhoods would give
a probability of bounded energy on the zero capacity set. -/
theorem high (hK : IsCompact K) (ne : K.Nonempty) (z : capacityOf K = 0) (B : ℝ) :
    ∀ᶠ n in atTop, (B:EReal) < V (car (thick K n)) := by
  have mono : Monotone (fun n => V (car (thick K n))) :=
    fun _ _ h => Vanti (car_mono (smaller K h))
  suffices ∃ n, (B:EReal) < V (car (thick K n)) by
    obtain ⟨n,hn⟩ := this
    exact (eventually_ge_atTop n).mono fun _ e => hn.trans_le (mono e)
  by_contra! h
  have c (n : ℕ) : IsCompact (car (thick K n)) := car_comp hK.cthickening
  have s (n : ℕ) : (car (thick K n)).Nonempty :=
    car_ne (ne.mono (self_subset_cthickening _))
  choose m prob sup eng using fun n => attained (c n) (s n)
  have : CompactSpace (car (thick K 0)) := isCompact_iff_compactSpace.mp (c 0)
  choose q eq using fun n => (have := prob n; lift (c 0).measurableSet (m n)
    (on_mono (sup n) (car_mono (smaller K (Nat.zero_le n)))))
  obtain ⟨p,σ,ss,lim⟩ := CompactSpace.tendsto_subseq q
  have all (n : ℕ) : OnSet (car (thick K n)) (out p) := by
    apply support_limit lim (c n).isClosed
    filter_upwards [ss.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    rw [Function.comp_apply,eq]
    exact on_mono (sup _) (car_mono (smaller K hj))
  have ok : OnSet (car K) (out p) := by
    suffices ∀ᵐ y ∂out p, y ∈ car K by rw [ae_iff] at this; exact this
    filter_upwards [ae_all_iff.mpr (fun n => carried (all n))] with y hy
    exact mem_car.mpr (inter hK _ hy)
  have low := lower (c 0) lim
  simp only [Function.comp_apply,eq,eng] at low
  have vb : V (car K) ≤ (B:EReal) := by
    apply le_trans (sInf_le (s := energies (car K)) ⟨out p,inferInstance,ok,rfl⟩)
    apply low.trans
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨j,hj⟩ := hb.exists
    exact hj.trans (h _)
  rw [full hK ne z] at vb
  exact (EReal.coe_ne_top _) (top_le_iff.mp vb)

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Thick
