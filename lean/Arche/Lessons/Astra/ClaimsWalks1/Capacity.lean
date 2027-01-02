import Arche.Lessons.Astra.ClaimsWalks1.Hitting
noncomputable section
namespace Arche.Lessons.Astra.ClaimsWalks1.Capacity
open Shared Hitting Finset Filter Topology
open scoped Classical
variable {V : Type*} (G : Net V) (o : V)

lemma on_cover {S : Finset V} {f : V → ℝ} (hs : covers G S f) :
    cost G f = ∑ x ∈ S, f x * lap G f x :=
  finsum_eq_sum_of_support_subset _ (s := S) (by
    intro x hx
    exact (hs x (left_ne_zero_of_mul (Function.mem_support.mp hx))).1)

lemma approx (n : ℕ) :
    cost G (H G ∅ o n) ≤ deg G o * (1 - mean G (H G ∅ o n) o) := by
  obtain ⟨S,h⟩ := cover_exists G (Hitting.finite G ∅ o n)
  have m : o ∈ S := (h o (by rw [home]; norm_num)).1
  rw [on_cover G h,← add_sum_erase _ _ m,lap_eq,home,one_mul]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro x hx
  exact mul_nonpos_of_nonneg_of_nonpos (bound G {o} ∅ n x).1
    (subharmonic G ∅ o n x (mem_erase.mp hx).1 (by simp))

lemma lower (b : ℝ) (hb : ∀ f : V → ℝ, (Function.support f).Finite → f o = 1 →
    b ≤ cost G f) : b ≤ deg G o * escape G o := by
  apply ge_of_tendsto ((tendsto_const_nhds.sub (tend_mean G {o} ∅ o)).const_mul (deg G o))
  exact Eventually.of_forall fun n =>
    (hb _ (Hitting.finite G ∅ o n) (home G ∅ o n)).trans (approx G o n)

lemma cross {f g : V → ℝ} {S : Finset V} (hs : covers G S f)
    (hg : (Function.support g).Finite) :
    2 * (∑ x ∈ S, f x * lap G g x) ≤ cost G f + cost G g := by
  rw [← mixed G S f g hs,← energy_eq G S f hs]
  apply le_trans _ (add_le_add le_rfl (energy_le G S hg))
  unfold energy
  rw [← add_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2), sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (G.w x y))
    (sq_nonneg (f x - f y - (g x - g y)))]

lemma upper {f : V → ℝ} (hf : (Function.support f).Finite) (ho : f o = 1) :
    deg G o * escape G o ≤ cost G f := by
  obtain ⟨S,h⟩ := cover_exists G hf
  have m := (h o (show f o ≠ 0 by rw [ho]; norm_num)).1
  have tl (x : V) : Tendsto (fun n => lap G (H G ∅ o n) x)
      atTop (𝓝 (lap G (hit G {o} ∅) x)) := by
    simp only [lap_eq]
    exact ((tend G {o} ∅ x).sub (tend_mean G {o} ∅ x)).const_mul _
  have L := (tendsto_finsetSum S (fun x _ => (tl x).const_mul (f x))).const_mul (2:ℝ)
  have R := (tendsto_const_nhds (x := cost G f)).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub (tend_mean G {o} ∅ o)).const_mul (deg G o))
  have hle := le_of_tendsto_of_tendsto L R (Eventually.of_forall fun n =>
    (cross G h (Hitting.finite G ∅ o n)).trans (add_le_add le_rfl (approx G o n)))
  rw [sum_eq_single_of_mem o m,ho,one_mul,lap_eq,show hit G {o} ∅ o = 1 by
    rw [eqn]; simp] at hle
  · unfold escape; linarith
  · intro x _ hx
    have e : hit G {o} ∅ x = mean G (hit G {o} ∅) x := by
      rw [eqn]; simp [hx]
    rw [lap_eq,e,sub_self,mul_zero,mul_zero]

theorem closing (K : Net V) (closed : ∀ x y, K.w x y ≤ G.w x y)
    (pos : 0 < deg K o) (h : escape G o = 0) : escape K o = 0 := by
  have t : deg K o * escape K o ≤ deg G o * escape G o := by
    apply lower
    intro f hf ho
    obtain ⟨S,hS⟩ := cover_exists K hf
    refine (upper K o hf ho).trans ?_
    rw [← energy_eq K S f hS]
    apply le_trans _ (energy_le G S hf)
    unfold energy
    gcongr with x _ y _
    exact closed _ _
  have r : mean K (hit K {o} ∅) o ≤ 1 :=
    (mean_le K (g := fun _ => 1) (fun x => (bound_hit K {o} ∅ x).2) o).trans_eq
      (mean_one K o pos)
  rw [h,mul_zero] at t
  exact le_antisymm (nonpos_of_mul_nonpos_right t pos) (sub_nonneg.mpr r)
end Arche.Lessons.Astra.ClaimsWalks1.Capacity
