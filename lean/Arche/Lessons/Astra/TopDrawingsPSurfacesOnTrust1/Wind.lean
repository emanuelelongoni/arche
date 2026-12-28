import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Change
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Extrema
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Smooth

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Wind
noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
open Set Filter IsManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.VectorFields.ZeroIndex
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.SurfaceWords Words Words.Gluing Realisation Complexes NormalForm SurfaceList
open LocalIndex (transport)
variable {M : Type} [TopologicalSpace M] [ChartedSpace LocalIndex.V M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M] {f : M → ℝ}
  {X : Fields.Field (𝓡 2) M} {p : M}

abbrev Sm (X : Fields.Field (𝓡 2) M) := Arche.Lessons.Manifolds.Flow.Smooth (𝓡 2) X

def ContinuousField (X : Fields.Field (𝓡 2) M) :=
  ∀ c : Chart (𝓡 2) M LocalIndex.V, ContinuousOn (loc c X) c.target

lemma cont (hX : Sm X) : ContinuousField X :=
  fun c _ hx => (loc_smooth c hx (hX _)).continuousAt.continuousWithinAt

def zeros (X : Fields.Field (𝓡 2) M) : Set M := {p | X p = 0}

def AtPoint (X : Fields.Field (𝓡 2) M) (p : M) (n : ℤ) :=
  IsIndex (transport (loc (chart (𝓡 2) p) X)) (LocalIndex.e (chart (𝓡 2) p p)) n

def value (X : Fields.Field (𝓡 2) M) (p : M) : ℤ :=
  if h : ∃ n, AtPoint X p n then h.choose else 0

def total (X : Fields.Field (𝓡 2) M) : ℤ :=
  if h : (zeros X).Finite then ∑ p ∈ h.toFinset, value X p else 0

def TwoWinds (M : Type) [TopologicalSpace M] [ChartedSpace LocalIndex.V M]
    [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] :=
  ∀ X Y : Fields.Field (𝓡 2) M, ContinuousField X → ContinuousField Y →
    (zeros X).Finite → (zeros Y).Finite → total X = total Y

lemma isolated (fin : (zeros X).Finite) (p : M) : ∀ᶠ q in 𝓝[≠] p, X q ≠ 0 := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(fin.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds
    (show p ∈ (zeros X \ {p})ᶜ by simp)] with q h hq using fun eq => h ⟨eq,hq⟩

lemma value_spec (hX : ContinuousField X) (fin : (zeros X).Finite) (p : M) :
    AtPoint X p (value X p) := by
  let c := chart (𝓡 2) p
  have hp : p ∈ c.source := mem_chart p
  have cv : ∀ᶠ x in 𝓝 (c p), ContinuousAt (loc c X) x := by
    filter_upwards [c.open_target.mem_nhds (mem_target c hp)] with x hx using
      (hX c).continuousAt (c.open_target.mem_nhds hx)
  obtain ⟨R,hR,h⟩ := punctured ((Change.punctured c hp (isolated fin p)).and
    ((LocalIndex.transport_cont cv).filter_mono nhdsWithin_le_nhds))
  obtain ⟨n,hn⟩ := circ_int hR (fun x hx d => (h x hx d).2) (fun x hx d => (h x hx d).1)
  have ex : ∃ n, AtPoint X p n := by
    refine ⟨n,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hn r hr.1 hr.2
  rw [value, dite_eq_left ex]
  exact ex.choose_spec

def partialIndex (f : M → ℝ) (p : M) (c : Chart (𝓡 2) M LocalIndex.V) (n : ℤ) :=
  IsIndex (transport (gradient (f ∘ c.symm))) (LocalIndex.e (c p)) n

lemma chart_diff (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (c : Chart (𝓡 2) M LocalIndex.V) (hp : p ∈ c.source) :
    ContDiffAt ℝ 2 (f ∘ c.symm) (c p) := by
  have sm : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn c.contMDiffOn_invFun)
  exact (sm.contDiffAt (c.open_target.mem_nhds (mem_target c hp))).of_le (by simp)

theorem comparison (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    (fin : {p | Crit (𝓡 2) f p}.Finite) :
    ∃ X : Fields.Field (𝓡 2) M, Sm X ∧ zeros X = {p | Crit (𝓡 2) f p} ∧
      ∀ p : M, ∀ c : Chart (𝓡 2) M LocalIndex.V, p ∈ c.source →
        ∀ n : ℤ, partialIndex f p c n ↔ n = value X p := by
  obtain ⟨X,hX,hz,_,pos⟩ := Gradient.exists_field hf
  have ze : zeros X = {p | Crit (𝓡 2) f p} := Set.ext hz
  have fx : (zeros X).Finite := ze.symm ▸ fin
  refine ⟨X,hX,ze,fun p c hp n => ?_⟩
  have cv : ∀ᶠ x in 𝓝 (c p), ContinuousAt (loc c X) x := by
    filter_upwards [c.open_target.mem_nhds (mem_target c hp)] with x hx using
      (loc_smooth c hx (hX _)).continuousAt
  have nh : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    have h := (c.symm.contMDiffOn.contMDiffAt
      (c.open_target.mem_nhds (mem_target c hp))).continuousAt
    rw [ContinuousAt,left_inv c hp] at h
    exact h
  have pp : ∀ᶠ x in 𝓝[≠] (c p), 0 < ⟪gradient (f ∘ c.symm) x, loc c X x⟫ := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [c.open_target.mem_nhds (mem_target c hp),
      nh.eventually (eventually_nhdsWithin_iff.mp (isolated fx p))] with x hx reg ne
    apply pos c x hx
    intro eq
    apply reg _ ((hz _).mpr eq)
    intro he
    exact ne (show x = c p from (right_inv c hx).symm.trans (congrArg c he))
  rw [partialIndex, LocalIndex.same_index (chart_diff hf c hp) cv pp]
  have hv := Change.change_chart hX (chart (𝓡 2) p) c (mem_chart p) hp (isolated fx p)
    (value_spec (cont hX) fx p)
  refine ⟨fun hn => ?_,fun eq => eq.symm ▸ hv⟩
  obtain ⟨_,h₁,h₂⟩ := (hn.and hv).exists
  exact_mod_cast h₁.symm.trans h₂


def number (f : M → ℝ) (k : M → ℕ) (n : ℕ) :=
  Nat.card {p // Crit (𝓡 2) f p ∧ k p = n}

def counts (f : M → ℝ) (k : M → ℕ) :=
  ∑ n ∈ Finset.range 3, (-1 : ℤ)^n * number f k n

theorem regroup (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    {k : M → ℕ} (hk : ∀ p, Crit (𝓡 2) f p → Nondeg (m := 2) f p (k p))
    (fin : {p | Crit (𝓡 2) f p}.Finite) (i : M → ℤ)
    (hi : ∀ p, Crit (𝓡 2) f p → ∀ c : Chart (𝓡 2) M LocalIndex.V, p ∈ c.source →
      ∀ n : ℤ, partialIndex f p c n ↔ n = i p) :
    ∑ p ∈ fin.toFinset, i p = counts f k := by
  have maps : ∀ p ∈ fin.toFinset, k p ∈ Finset.range 3 := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Extrema.bound hf hk p (fin.mem_toFinset.mp hp)))
  rw [← Finset.sum_fiberwise_of_maps_to maps, counts]
  refine Finset.sum_congr rfl fun n _ => ?_
  let s := fin.toFinset.filter (k · = n)
  have he : (s : Set M) = {p | Crit (𝓡 2) f p ∧ k p = n} := by ext; simp [s]
  have card : number f k n = s.card := by
    change Nat.card ↥({p | Crit (𝓡 2) f p ∧ k p = n} : Set M) = _
    rw [← he]
    simp
  have val : ∀ p ∈ s, i p = (-1 : ℤ)^n := by
    intro p hp
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
    have hc := fin.mem_toFinset.mp hm
    obtain ⟨_,c,hp,hd,hk'⟩ := hk p hc
    have eq := Gradient.critical_iff hf c (mem_target c hp)
    rw [left_inv c hp] at eq
    have ind := LocalIndex.nondegenerate (chart_diff hf c hp) (eq.mpr hc) hd
    exact ((hi p hc c hp _).mp ind).symm.trans (congrArg (fun l : ℕ => (-1:ℤ)^l) (hk'.trans hn))
  rw [Finset.sum_congr (s₁ := s) (s₂ := s) (g := fun _ => (-1:ℤ)^n) rfl val,
      Finset.sum_const,nsmul_eq_mul,card,mul_comm]


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Wind
