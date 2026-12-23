import Mathlib
import Arche.Lessons.Haar.PeterWeyl

noncomputable section
namespace Arche.Lessons.Haar.Faithful
open Set

variable {G : Type} [Group G] [MetricSpace G] [CompactSpace G]

def Small (U : Set G) : Prop :=
  ∀ H : Subgroup G, (H : Set G) ⊆ U → ∀ x ∈ H, x = 1

/-- top.haar.faithful.proof, step 1 after point separation. A finite subfamily
has trivial common kernel, including the empty subcover case. -/
theorem finiteKernel {ι : Type*} {E : ι → Type} [∀ i, Monoid (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, T2Space (E i)]
    (ρ : ∀ i, G →* E i) (hc : ∀ i, Continuous (ρ i))
    {U : Set G} (ho : IsOpen U) (hu : Small U)
    (cover : ∀ x ∉ U, ∃ i, ρ i x ≠ 1) :
    ∃ s : Finset ι, ∀ x : G, (∀ i ∈ s, ρ i x = 1) → x = 1 := by
  let V := fun i => {x | ρ i x ≠ 1}
  have op : ∀ i, IsOpen (V i) := fun i => isOpen_ne_fun (hc i) continuous_const
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover V op
    (fun x hx => mem_iUnion.mpr (cover x hx))
  let H : Subgroup G :=
    { carrier := {x | ∀ i ∈ s, ρ i x = 1}
      one_mem' := fun i _ => map_one _
      mul_mem' := fun {x y} hx hy i hi => by rw [map_mul, hx i hi, hy i hi, one_mul]
      inv_mem' := fun {x} hx i hi => by
        have h := map_mul (ρ i) x⁻¹ x
        rw [inv_mul_cancel, map_one, hx i hi, mul_one] at h
        exact h.symm }
  have inside : (H : Set G) ⊆ U := by
    intro x hx
    by_contra hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hn)
    obtain ⟨his, h⟩ := mem_iUnion.mp hi
    exact h (hx i his)
  exact ⟨s, hu H inside⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma square (a : E →L[ℂ] E) (ha : ‖a - 1‖ ≤ 1/2) :
    3/2 * ‖a - 1‖ ≤ ‖a^2 - 1‖ := by
  let b := a - 1
  have id : a^2 - 1 - b*b = (2 : ℂ) • b := by
    rw [two_smul]
    dsimp [b]
    noncomm_ring
  have t := norm_sub_le (a^2 - 1) (b*b)
  rw [id, norm_smul, Complex.norm_ofNat] at t
  change ‖b‖ ≤ 1/2 at ha
  change 3/2 * ‖b‖ ≤ _
  nlinarith [norm_mul_le b b, norm_nonneg b]

omit [CompactSpace G] in
/-- top.haar.faithful.proof, step 2. Pull the half-unit ball back
and iterate the lower bound along successive squares. -/
theorem smallOfFaithful (ρ : G →* (E →L[ℂ] E)) (hc : Continuous ρ)
    (hinj : Function.Injective ρ) : ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ Small U := by
  refine ⟨{x | ‖ρ x - 1‖ < 1/2}, isOpen_lt (hc.sub continuous_const).norm
    continuous_const, by simp, ?_⟩
  intro H h x hx
  have bound (n : ℕ) : ‖(ρ x)^(2^n) - 1‖ ≤ 1/2 := by
    rw [← map_pow]
    exact le_of_lt (h (H.pow_mem hx _))
  have growth (n : ℕ) : (3/2 : ℝ)^n * ‖ρ x - 1‖ ≤ ‖(ρ x)^(2^n) - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, pow_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (square _ (bound n))
  apply hinj
  rw [map_one, ← sub_eq_zero, ← norm_eq_zero]
  by_contra hn
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt ((1/2) / ‖ρ x - 1‖) (by norm_num : (1:ℝ) < 3/2)
  exact (not_lt_of_ge ((growth n).trans (bound n))) ((div_lt_iff₀ hp).mp hn')

structure Rep (G : Type) [Group G] [MetricSpace G] where
  V : Type
  [add : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  [dim : FiniteDimensional ℂ V]
  [nonzero : Nontrivial V]
  act : G →* (V →L[ℂ] V)
  cont : Continuous act

attribute [instance] Rep.add Rep.space Rep.dim Rep.nonzero

/-- top.haar.faithful.proof, both implications with the separation
obligation retained explicitly on the right. -/
theorem criterion :
    (∃ r : Rep G, Function.Injective r.act) ↔
    (∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ Small U) ∧
    ∀ x : G, x ≠ 1 → ∃ r : Rep G, r.act x ≠ 1 := by
  classical
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨smallOfFaithful r.act r.cont hr, fun x hx =>
      ⟨r, fun h => hx (hr (h.trans (map_one r.act).symm))⟩⟩
  rintro ⟨⟨U, ho, he, hu⟩, sep⟩
  obtain ⟨s, hs⟩ := finiteKernel (fun r : Rep G => r.act) Rep.cont ho hu
    (fun x hx => sep x (by rintro rfl; contradiction))
  let t := insert (show Rep G from { V := ℂ, act := 1, cont := continuous_const }) s
  let e := (Fintype.equivFin ↥t).symm
  have : Nonempty ↥t := ⟨⟨_, Finset.mem_insert_self _ _⟩⟩
  have : Nonempty (Fin (Fintype.card ↥t)) := Nonempty.map e.symm inferInstance
  let W := (i : Fin (Fintype.card ↥t)) → (e i).val.V
  let a : G →* (W →L[ℂ] W) :=
    { toFun := fun x => ContinuousLinearMap.pi fun i : Fin (Fintype.card ↥t) =>
        ((e i).val.act x).comp (ContinuousLinearMap.proj i)
      map_one' := by ext v i; change (e i).val.act 1 (v i) = v i; rw [map_one]; rfl
      map_mul' := by
        intro x y
        ext v i
        change (e i).val.act (x*y) (v i) = (e i).val.act x ((e i).val.act y (v i))
        rw [map_mul]; rfl }
  have ca : Continuous a := continuous_clm_apply.mpr fun v =>
    continuous_pi fun i => (e i).val.cont.clm_apply (continuous_const (y := v i))
  refine ⟨{ V := W, act := a, cont := ca }, ?_⟩
  intro x y h
  apply inv_mul_eq_one.mp
  apply hs
  intro r hr
  let i := e.symm ⟨r, Finset.mem_insert_of_mem hr⟩
  have eq : a (x⁻¹*y) = 1 := by
    rw [map_mul, ← show a x = a y from h, ← map_mul, inv_mul_cancel, map_one]
  have hi : (e i).val = r := by simp [i]
  rw [← hi]
  ext v
  have coord := congrArg (fun b : W →L[ℂ] W => b (Pi.single i v) i) eq
  change (e i).val.act (x⁻¹*y) ((Pi.single i v : W) i) = (Pi.single i v : W) i at coord
  simpa using coord

open MeasureTheory Measure

/-- top.haar.faithful.proof. Peter–Weyl supplies the separating family for
the finite subcover. In the converse direction square inside the half-ball. -/
theorem faithful [IsTopologicalGroup G] :
    (∃ r : Rep G, Function.Injective r.act) ↔
      ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ Small U := by
  rw [criterion]
  refine and_iff_left_of_imp (fun _ x hx => ?_)
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ :
    TopologicalSpace.PositiveCompacts G)
  have : IsProbabilityMeasure μ := ⟨haarMeasure_self⟩
  obtain ⟨f,⟨V,add,space,dim,a,ha,W,st,nz,simple,v,hv,l,eq⟩,hn⟩ :=
    PeterWeyl.separates μ x hx
  have : Nontrivial V := by
    obtain ⟨w,_,hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    exact ⟨w,0,hw⟩
  refine ⟨{ V := V,act := a,cont := ha },?_⟩
  change a x ≠ 1
  intro h
  exact hn (by rw [eq,eq,h,map_one])
end Arche.Lessons.Haar.Faithful
