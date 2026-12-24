import Arche.Lessons.Metrisation.SmallPaths
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Find

/-! Extend a map from a compact subset of `[0,1]` over the gaps. -/

namespace Arche.Lessons.Metrisation.HahnMazurkiewiczGaps
open Set Metric Filter Topology

/-- A gap `(a,b)` of `C`: the ends are in `C` and no point of `C` lies between them. -/
structure Gap (C : Set ℝ) where
  a : C
  b : C
  lt : (a:ℝ) < b
  free : ∀ c ∈ C, ¬ ((a:ℝ) < c ∧ c < b)

variable {C : Set ℝ}

/-- Two gaps with a common point are equal. -/
lemma Gap.eq {G H : Gap C} {s : ℝ} (hG : s ∈ Ioo (G.a:ℝ) G.b) (hH : s ∈ Ioo (H.a:ℝ) H.b) :
    G = H := by
  have key (G H : Gap C) (hG : s ∈ Ioo (G.a:ℝ) G.b) (hH : s ∈ Ioo (H.a:ℝ) H.b) :
      (G.a:ℝ) ≤ H.a ∧ (H.b:ℝ) ≤ G.b :=
    ⟨not_lt.mp fun h => H.free _ G.a.2 ⟨h, hG.1.trans hH.2⟩,
      not_lt.mp fun h => H.free _ G.b.2 ⟨hH.1.trans hG.2, h⟩⟩
  have h1 := key G H hG hH
  have h2 := key H G hH hG
  have ea : G.a = H.a := Subtype.ext (le_antisymm h1.1 h2.1)
  have eb : G.b = H.b := Subtype.ext (le_antisymm h2.2 h1.2)
  cases G; cases H; simp_all

/-- Every other point of the interval lies in a gap. -/
lemma exists_gap (hC : IsCompact C) (h0 : (0:ℝ) ∈ C) (h1 : (1:ℝ) ∈ C) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (hn : s ∉ C) : ∃ G : Gap C, s ∈ Ioo (G.a:ℝ) G.b := by
  obtain ⟨a, ha, ga⟩ := (hC.inter_right isClosed_Iic).exists_isGreatest ⟨0, h0, hs.1⟩
  obtain ⟨b, hb, lb⟩ := (hC.inter_right isClosed_Ici).exists_isLeast ⟨1, h1, hs.2⟩
  have has : a < s := lt_of_le_of_ne ha.2 fun h => hn (h ▸ ha.1)
  have hsb : s < b := lt_of_le_of_ne hb.2 fun h => hn (h ▸ hb.1)
  refine ⟨⟨⟨a, ha.1⟩, ⟨b, hb.1⟩, has.trans hsb, fun c hc h => ?_⟩, has, hsb⟩
  rcases le_total c s with hcs | hcs
  · exact (ga ⟨hc, hcs⟩).not_gt h.1
  · exact (lb ⟨hc, hcs⟩).not_gt h.2

/-- The gaps are the components of `[0,1] ∖ C`. -/
theorem component (hC01 : C ⊆ Icc 0 1) (G : Gap C) {s : ℝ} (hs : s ∈ Ioo (G.a:ℝ) G.b) :
    connectedComponentIn (Icc 0 1 \ C) s = Ioo (G.a:ℝ) G.b := by
  have hsub : Ioo (G.a:ℝ) G.b ⊆ Icc 0 1 \ C := fun t ht =>
    ⟨⟨(hC01 G.a.2).1.trans ht.1.le, ht.2.le.trans (hC01 G.b.2).2⟩, fun h => G.free t h ht⟩
  refine Subset.antisymm (fun z hz => ?_) (isPreconnected_Ioo.subset_connectedComponentIn hs hsub)
  have hm := mem_connectedComponentIn (hsub hs)
  have hp := isPreconnected_connectedComponentIn (F := Icc 0 1 \ C) (x := s)
  have hc := connectedComponentIn_subset (Icc 0 1 \ C) s
  constructor
  · by_contra h
    exact (hc (hp.Icc_subset hz hm ⟨not_lt.mp h, hs.1.le⟩)).2 G.a.2
  · by_contra h
    exact (hc (hp.Icc_subset hm hz ⟨hs.2.le, not_lt.mp h⟩)).2 G.b.2

/-- Only finitely many gaps are longer than a given number, since the gaps are disjoint. -/
lemma finite_long (hC01 : C ⊆ Icc 0 1) {l : ℝ} (hl : 0 < l) :
    {G : Gap C | l ≤ (G.b:ℝ) - G.a}.Finite := by
  have key (G H : Gap C) (hG : l ≤ (G.b:ℝ) - G.a) (h : (G.a:ℝ) < H.a) :
      ⌊(G.a:ℝ)/l⌋₊ < ⌊(H.a:ℝ)/l⌋₊ := by
    have h1 : (G.b:ℝ) ≤ H.a := not_lt.mp fun h' => G.free _ H.a.2 ⟨h, h'⟩
    have h2 : (G.a:ℝ)/l + 1 ≤ H.a/l := by
      rw [div_add_one hl.ne']; gcongr; linarith
    have h3 := Nat.floor_le_floor h2
    rw [Nat.floor_add_one (div_nonneg (hC01 G.a.2).1 hl.le)] at h3
    exact h3
  refine Set.Finite.of_injOn (f := fun G : Gap C => ⌊(G.a:ℝ)/l⌋₊) (t := Iic ⌊1/l⌋₊)
    (fun G _ => ?_) (fun G hG H hH e => ?_) (finite_Iic _)
  · exact Nat.floor_le_floor (by gcongr; exact (hC01 G.a.2).2)
  · rcases lt_trichotomy (G.a:ℝ) H.a with h | h | h
    · exact absurd e (key G H hG h).ne
    · have lt := lt_min G.lt (h ▸ H.lt)
      obtain ⟨s, h1, h2⟩ := exists_between lt
      exact Gap.eq ⟨h1, h2.trans_le (min_le_left _ _)⟩
        ⟨h ▸ h1, h2.trans_le (min_le_right _ _)⟩
    · exact absurd e (key H G hH h).ne'

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]

/-- Step 4. Paths over the gaps, all but finitely many of them short. The path `F G` is a map on
the whole line, constant outside the gap. -/
theorem gap_paths (hC : IsCompact C) (hC01 : C ⊆ Icc 0 1) {φ : C → X} (hφ : Continuous φ) :
    ∃ F : Gap C → ℝ → X, (∀ G, Continuous (F G) ∧ F G G.a = φ G.a ∧ F G G.b = φ G.b) ∧
      ∀ ε > 0, {G | ¬ ∀ s t, dist (F G s) (F G t) ≤ ε}.Finite := by
  classical
  have pos (n : ℕ) : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  choose δ hδ short using fun n : ℕ => SmallPaths.short (X := X) (pos n)
  -- the path for the largest possible number, or any path
  have one (G : Gap C) : ∃ p : unitInterval → X, Continuous p ∧ p 0 = φ G.a ∧ p 1 = φ G.b ∧
      ∀ n ≤ ⌊1/((G.b:ℝ) - G.a)⌋₊, dist (φ G.a) (φ G.b) < δ n →
        ∀ s t, dist (p s) (p t) ≤ 1/((n:ℝ)+1) := by
    let P (n : ℕ) := dist (φ G.a) (φ G.b) < δ n
    let N := ⌊1/((G.b:ℝ) - G.a)⌋₊
    by_cases h : ∃ n ≤ N, P n
    · obtain ⟨n, hn, hP⟩ := h
      obtain ⟨p, cp, p0, p1, hp⟩ := short _ _ _ (Nat.findGreatest_spec (P := P) hn hP)
      refine ⟨p, cp, p0, p1, fun k hk hPk s t => (hp s t).trans ?_⟩
      have := Nat.le_findGreatest (P := P) hk hPk
      gcongr
    · obtain ⟨p, cp, p0, p1, -⟩ := SmallPaths.path (X := X) isOpen_univ isConnected_univ
        (mem_univ (φ G.a)) (mem_univ (φ G.b))
      exact ⟨p, cp, p0, p1, fun k hk hPk => absurd ⟨k, hk, hPk⟩ h⟩
  choose p cp p0 p1 hp using one
  let F (G : Gap C) (s : ℝ) : X := p G (projIcc 0 1 zero_le_one ((s - G.a)/(G.b - G.a)))
  refine ⟨F, fun G => ⟨?_, ?_, ?_⟩, fun ε hε => ?_⟩
  · exact (cp G).comp (continuous_projIcc.comp (by fun_prop))
  · change p G (projIcc 0 1 zero_le_one (((G.a:ℝ) - G.a)/(G.b - G.a))) = _
    rw [sub_self, zero_div, projIcc_left]; exact p0 G
  · change p G (projIcc 0 1 zero_le_one (((G.b:ℝ) - G.a)/(G.b - G.a))) = _
    rw [div_self (sub_pos.mpr G.lt).ne', projIcc_right]; exact p1 G
  -- for fixed `n`, all short gaps have `n(G) ≥ n`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have := isCompact_iff_compactSpace.mp hC
  obtain ⟨η, hη, uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hφ) (δ n) (hδ n)
  refine (finite_long hC01 (lt_min hη (pos n))).subset fun G hG => ?_
  rw [mem_ofPred_eq]
  by_contra hlen
  obtain ⟨l1, l2⟩ := lt_min_iff.mp (not_le.mp hlen)
  have hd := sub_pos.mpr G.lt
  refine hG fun s t => (hp G n (Nat.le_floor ?_) (uc ?_) _ _).trans hn.le
  · rw [le_div_iff₀ hd]
    rw [lt_div_iff₀ (by positivity)] at l2
    nlinarith
  · rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos hd]; exact l1

/-- Step 5. The extension over the gaps is continuous. -/
theorem extend (hC : IsCompact C) (hC01 : C ⊆ Icc 0 1) (h0 : (0:ℝ) ∈ C) (h1 : (1:ℝ) ∈ C)
    {φ : C → X} (hφ : Continuous φ) :
    ∃ f : unitInterval → X, Continuous f ∧ ∀ c : C, f ⟨c, hC01 c.2⟩ = φ c := by
  classical
  obtain ⟨F, hF, fin⟩ := gap_paths hC hC01 hφ
  choose gap hgap using fun (s : unitInterval) (hn : (s:ℝ) ∉ C) => exists_gap hC h0 h1 s.2 hn
  let f (s : unitInterval) : X := if h : (s:ℝ) ∈ C then φ ⟨s, h⟩ else F (gap s h) s
  have onC (s : unitInterval) (h : (s:ℝ) ∈ C) : f s = φ ⟨s, h⟩ := dite_eq_left h
  have onG (G : Gap C) (s : unitInterval) (h : (s:ℝ) ∈ Ioo (G.a:ℝ) G.b) : f s = F G s := by
    have hn : (s:ℝ) ∉ C := fun hc => G.free _ hc h
    rw [← Gap.eq (hgap s hn) h]
    exact dite_eq_right hn
  refine ⟨f, continuous_iff_continuousAt.mpr fun c => ?_, fun c => onC _ c.2⟩
  by_cases hc : (c:ℝ) ∈ C
  swap
  · -- the gaps are open
    have ev : f =ᶠ[𝓝 c] fun s => F (gap c hc) s := by
      filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (hgap c hc).1 (hgap c hc).2)] with s hs
      exact onG _ s hs
    exact ((hF _).1.comp continuous_subtypeVal).continuousAt.congr ev.symm
  refine Metric.tendsto_nhds.mpr fun ε' hε' => ?_
  obtain ⟨ε, hε, hεε⟩ : ∃ ε > 0, 2*ε < ε' := ⟨ε'/3, by positivity, by linarith⟩
  obtain ⟨η, hη, near⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := ⟨c, hc⟩)) ε hε
  -- the finitely many gaps with a long path
  have few : ∀ᶠ s : unitInterval in 𝓝 c, ∀ G ∈ {G | ¬ ∀ s t, dist (F G s) (F G t) ≤ ε},
      (s:ℝ) ∈ Ioo (G.a:ℝ) G.b → dist (F G s) (φ ⟨c, hc⟩) ≤ ε := by
    refine (eventually_all_finite (fin ε hε)).mpr fun G _ => ?_
    have cts : ContinuousAt (fun s : unitInterval => F G s) c :=
      ((hF G).1.comp continuous_subtypeVal).continuousAt
    by_cases ha : (c:ℝ) = G.a
    · have e : F G c = φ ⟨c, hc⟩ :=
        (congrArg (F G) ha).trans ((hF G).2.1.trans (congrArg φ (Subtype.ext ha.symm)))
      filter_upwards [Metric.tendsto_nhds.mp cts ε hε] with s hs _
      exact e ▸ hs.le
    by_cases hb : (c:ℝ) = G.b
    · have e : F G c = φ ⟨c, hc⟩ :=
        (congrArg (F G) hb).trans ((hF G).2.2.trans (congrArg φ (Subtype.ext hb.symm)))
      filter_upwards [Metric.tendsto_nhds.mp cts ε hε] with s hs _
      exact e ▸ hs.le
    have out : (c:ℝ) ∈ (Icc (G.a:ℝ) G.b)ᶜ := fun h =>
      G.free _ hc ⟨lt_of_le_of_ne h.1 (Ne.symm ha), lt_of_le_of_ne h.2 hb⟩
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (isClosed_Icc.isOpen_compl.mem_nhds out)] with s hs hs'
    exact absurd (Ioo_subset_Icc_self hs') hs
  filter_upwards [few, ball_mem_nhds c hη] with s hs hsη
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hsη
  rw [onC c hc]
  by_cases hsC : (s:ℝ) ∈ C
  · rw [onC s hsC]
    have := near (x := ⟨s, hsC⟩) (by rw [Subtype.dist_eq, Real.dist_eq]; exact hsη)
    linarith
  obtain ⟨G, hG⟩ : ∃ G : Gap C, (s:ℝ) ∈ Ioo (G.a:ℝ) G.b := ⟨_, hgap s hsC⟩
  rw [onG G s hG]
  by_cases bad : ∀ s t, dist (F G s) (F G t) ≤ ε
  swap
  · linarith [hs G bad hG]
  -- the end of the gap between `c` and `s`
  obtain ⟨e, he, hec⟩ : ∃ e : C, F G e = φ e ∧ |(e:ℝ) - c| < η := by
    rw [abs_lt] at hsη
    have h1 := hG.1
    have h2 := hG.2
    rcases le_or_gt (c:ℝ) G.a with h | h
    · exact ⟨G.a, (hF G).2.1, by rw [abs_lt]; constructor <;> linarith⟩
    · have h' : (G.b:ℝ) ≤ c := not_lt.mp fun h' => G.free _ hc ⟨h, h'⟩
      exact ⟨G.b, (hF G).2.2, by rw [abs_lt]; constructor <;> linarith⟩
  have h2 := near (x := e) (by rw [Subtype.dist_eq, Real.dist_eq]; exact hec)
  have h1 := bad s e
  rw [he] at h1
  linarith [dist_triangle (F G s) (φ e) (φ ⟨c, hc⟩)]

end Arche.Lessons.Metrisation.HahnMazurkiewiczGaps
