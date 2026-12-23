import Arche.Lessons.RiemannSurfaces.Functions
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.LocallyConstant.Basic

/-!
The local form of a holomorphic map and its degree on compact surfaces.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.Degree
open Shared Functions
set_option linter.unusedSectionVars false

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  {f : X → Y} {p : X} {u : OpenPartialHomeomorph X ℂ} {c : OpenPartialHomeomorph Y ℂ}

/-- `f` is `z ↦ z ^ n` in the chart `u` at `p` and the chart `c` at `f p`. -/
def IsPower (f : X → Y) (p : X) (n : ℕ) (u : OpenPartialHomeomorph X ℂ)
    (c : OpenPartialHomeomorph Y ℂ) : Prop :=
  u ∈ Charts X ∧ c ∈ Charts Y ∧ p ∈ u.source ∧ f p ∈ c.source ∧ u p = 0 ∧ c (f p) = 0 ∧
    ∀ x ∈ u.source, f x ∈ c.source ∧ c (f x) = u x ^ n

/-- A power has only one ramified point. -/
lemma IsPower.other {n : ℕ} (h : IsPower f p n u c) (hf : Holo f) (hn : n ≠ 0) {x : X}
    (hx : x ∈ u.source) (ne : x ≠ p) : ram f x = 1 := by
  obtain ⟨hu, hc, pu, -, u0, -, k⟩ := h
  have ne : u x ≠ 0 := fun e => ne (u.injOn hx pu (e.trans u0.symm))
  refine ram_one (hf x) hu hc hx (k x hx).1 ?_
  have ev : inCharts u c f =ᶠ[𝓝 (u x)] fun z => z ^ n := by
    filter_upwards [u.open_target.mem_nhds (u.map_source hx)] with z hz
    simp only [inCharts, (k _ (u.map_target hz)).2, u.right_inv hz]
  rw [ev.deriv_eq]
  simp [hn, ne]

lemma roots {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    {z : ℂ | z ^ n = w}.Finite ∧ {z : ℂ | z ^ n = w}.ncard = n := by
  classical
  have e : {z : ℂ | z ^ n = w} = ((Polynomial.nthRoots n w).toFinset : Set ℂ) := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  have pr := Complex.isPrimitiveRoot_exp n hn.ne'
  have ex : ∃ a : ℂ, a ^ n = w := ⟨w ^ ((n : ℂ)⁻¹), Complex.cpow_nat_inv_pow w hn.ne'⟩
  refine ⟨e ▸ Finset.finite_toSet _, ?_⟩
  rw [e, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (pr.nthRoots_nodup hw),
    pr.card_nthRoots, ite_eq_left ex]

/-- In a disc on which `f` is a power, each value near `f p` is taken `ram f p` times. -/
lemma localCount (h : IsPower f p (ram f p) u c) (hf : Holo f) (hr : 0 < ram f p) {r : ℝ}
    (hr0 : 0 < r) (ht : u.target = ball 0 r) {q : Y} (hq : q ∈ c.source)
    (hw : ‖c q‖ < r ^ ram f p) :
    (u.source ∩ f ⁻¹' {q}).Finite ∧ ∑ᶠ x ∈ u.source ∩ f ⁻¹' {q}, ram f x = ram f p := by
  have h' := h
  obtain ⟨hu, hc, pu, pc, u0, c0, k⟩ := h
  by_cases hz : c q = 0
  · have qe : q = f p := c.injOn hq pc (hz.trans c0.symm)
    have : u.source ∩ f ⁻¹' {q} = {p} := by
      ext x
      constructor
      · rintro ⟨hx, hv⟩
        have e := (k x hx).2
        rw [show f x = q from hv, hz] at e
        exact u.injOn hx pu ((pow_eq_zero_iff hr.ne').mp e.symm |>.trans u0.symm)
      · rintro rfl; exact ⟨pu, qe.symm⟩
    rw [this]
    exact ⟨finite_singleton p, by simp⟩
  · obtain ⟨fin, card⟩ := roots hr hz
    have im : u '' (u.source ∩ f ⁻¹' {q}) = {z | z ^ ram f p = c q} := by
      ext z
      constructor
      · rintro ⟨x, ⟨hx, hv⟩, rfl⟩
        rw [mem_ofPred_eq, ← (k x hx).2, show f x = q from hv]
      · intro e
        have hb : z ∈ u.target := by
          rw [ht, mem_ball_zero_iff]
          refine lt_of_pow_lt_pow_left₀ (ram f p) hr0.le ?_
          rwa [← norm_pow, show z ^ ram f p = c q from e]
        refine ⟨u.symm z, ⟨u.map_target hb, ?_⟩, u.right_inv hb⟩
        obtain ⟨h1, h2⟩ := k _ (u.map_target hb)
        rw [u.right_inv hb] at h2
        exact c.injOn h1 hq (h2.trans e)
    have inj : InjOn u (u.source ∩ f ⁻¹' {q}) := u.injOn.mono inter_subset_left
    have fi : (u.source ∩ f ⁻¹' {q}).Finite := Finite.of_finite_image (im ▸ fin) inj
    refine ⟨fi, ?_⟩
    have one : ∀ x ∈ u.source ∩ f ⁻¹' {q}, ram f x = 1 := ?_
    · rw [finsum_mem_congr rfl one, finsum_mem_eq_finite_toFinset_sum _ fi, Finset.sum_const,
        smul_eq_mul, mul_one, ← ncard_eq_toFinset_card _ fi, ← inj.ncard_image, im, card]
    rintro x ⟨hx, hv⟩
    refine h'.other hf hr.ne' hx ?_
    rintro rfl
    exact hz (by rw [← show f x = q from hv, c0])

section
variable [T2Space X] [T2Space Y] [ConnectedSpace X] [ConnectedSpace Y]

/-- Part (a): powers in suitable charts. The disc in `X` is as small as we like. -/
lemma powerAt (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (hc : c ∈ Charts Y) (hq : f p ∈ c.source)
    (c0 : c (f p) = 0) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ u r, 0 < r ∧ IsPower f p (ram f p) u c ∧ u.source ⊆ V ∧ u.target = ball 0 r := by
  obtain ⟨r, hr, h⟩ := local_form (hf p) (ram_pos hf hn p).ne' hc hq c0 hV
  obtain ⟨u, hu, pu, sV, u0, tu, k⟩ := h r hr le_rfl
  exact ⟨u, r, hr, ⟨hu, hc, pu, hq, u0, c0, k⟩, sV, tu⟩

lemma stepOne (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) :
    (∀ p, ∃! n : ℕ, 1 ≤ n ∧ ∃ u c, IsPower f p n u c) ∧ (∀ p, ∃ u c, IsPower f p (ram f p) u c) ∧
      ∀ x, ¬ AccPt x (𝓟 {p | 1 < ram f p}) := by
  have ex (p : X) : ∃ u c, IsPower f p (ram f p) u c := by
    obtain ⟨c, hc, hq, c0⟩ := centred (f p)
    obtain ⟨u, r, -, h, -⟩ := powerAt hf hn hc hq c0 univ_mem
    exact ⟨u, c, h⟩
  refine ⟨fun p => ⟨ram f p, ⟨ram_pos hf hn p, ex p⟩, ?_⟩, ex, fun x hx => ?_⟩
  · rintro n ⟨-, u, c, hu, hc, pu, pc, u0, c0, k⟩
    refine (ram_of_pow (hf p) hu hc pu pc u0 c0 ?_).symm
    filter_upwards [u.open_source.mem_nhds pu] with x hx using (k x hx).2
  · rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx ((ram_near hf (ram_pos hf hn x).ne').mono fun y hy h => by
      exact lt_irrefl 1 (hy ▸ (show 1 < ram f y from h)))

/-- A nonconstant holomorphic map is open. -/
lemma isOpenMap (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) : IsOpenMap f := by
  refine isOpenMap_iff_nhds_le.mpr fun p => ?_
  rw [le_map_iff]
  intro V hV
  obtain ⟨c, hc, hq, c0⟩ := centred (f p)
  obtain ⟨u, r, hr, h, sV, tu⟩ := powerAt hf hn hc hq c0 hV
  have : ∀ᶠ y in 𝓝 (f p), ‖c y‖ < r ^ ram f p :=
    (c.continuousAt hq).norm.eventually_lt continuousAt_const (by simp [c0, hr])
  filter_upwards [this, c.open_source.mem_nhds hq] with y hy hs
  have hz := localCount h hf (ram_pos hf hn p) hr tu hs hy
  obtain ⟨x, hx⟩ : (u.source ∩ f ⁻¹' {y}).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have := hz.2
    rw [he, finsum_mem_empty] at this
    exact (ram_pos hf hn p).ne this
  exact ⟨x, sV hx.1, hx.2⟩

lemma fibre [CompactSpace X] (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (q : Y) :
    (f ⁻¹' {q}).Finite :=
  finite_of_near (P := fun x => f x = q) fun p => eventually_ne hf hn p q

/-- The sum of the indices over a fibre does not jump. -/
lemma locallyConstant [CompactSpace X] (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) (q : Y) :
    ∀ᶠ y in 𝓝 q, ∑ᶠ p ∈ f ⁻¹' {y}, ram f p = ∑ᶠ p ∈ f ⁻¹' {q}, ram f p := by
  obtain ⟨c, hc, hq, c0⟩ := centred q
  have fin := fibre hf hn q
  obtain ⟨U, hU, dU⟩ := fin.t2_separation
  have ch (p : X) : ∃ u r, p ∈ f ⁻¹' {q} →
      0 < r ∧ IsPower f p (ram f p) u c ∧ u.source ⊆ U p ∧ u.target = ball 0 r := by
    by_cases hp : f p = q
    · obtain ⟨u, r, h⟩ := powerAt hf hn hc (hp ▸ hq) (hp ▸ c0) ((hU p).2.mem_nhds (hU p).1)
      exact ⟨u, r, fun _ => h⟩
    · exact ⟨chartAt ℂ p, 0, fun h => absurd h hp⟩
  choose u r hur using ch
  let K := (⋃ p ∈ f ⁻¹' {q}, (u p).source)ᶜ
  have cK : IsClosed K := (isOpen_biUnion fun p _ => (u p).open_source).isClosed_compl
  have cf : IsClosed (f '' K) := (cK.isCompact.image hf.continuous).isClosed
  have qK : q ∉ f '' K := by
    rintro ⟨p, hK, hp⟩
    exact hK (mem_biUnion hp (hur p hp).2.1.2.2.1)
  have small : ∀ᶠ y in 𝓝 q, ∀ p ∈ f ⁻¹' {q}, ‖c y‖ < r p ^ ram f p := by
    refine (eventually_all_finite fin).mpr fun p hp => ?_
    exact (c.continuousAt hq).norm.eventually_lt continuousAt_const
      (by simp [c0, (hur p hp).1])
  filter_upwards [small, c.open_source.mem_nhds hq, cf.isOpen_compl.mem_nhds qK] with y hy hs hK
  have cnt (p) (hp : p ∈ f ⁻¹' {q}) :=
    localCount (hur p hp).2.1 hf (ram_pos hf hn p) (hur p hp).1 (hur p hp).2.2.2 hs (hy p hp)
  have cover : f ⁻¹' {y} = ⋃ p ∈ f ⁻¹' {q}, ((u p).source ∩ f ⁻¹' {y}) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    refine ⟨fun hx => ?_, fun h => by obtain ⟨_, _, _, h⟩ := h; exact h⟩
    have : x ∉ K := fun h => hK ⟨x, h, hx⟩
    simp only [K, mem_compl_iff, not_not, mem_iUnion, exists_prop] at this
    obtain ⟨p, hp, hx'⟩ := this
    exact ⟨p, hp, hx', hx⟩
  have dis : (f ⁻¹' {q}).PairwiseDisjoint fun p => (u p).source ∩ f ⁻¹' {y} :=
    fun p hp p' hp' ne => (dU hp hp' ne).mono (inter_subset_left.trans (hur p hp).2.2.1)
      (inter_subset_left.trans (hur p' hp').2.2.1)
  rw [cover, finsum_mem_biUnion dis fin fun p hp => (cnt p hp).1]
  exact finsum_mem_congr rfl fun p hp => (cnt p hp).2

/-- Part (b). -/
theorem stepTwo [CompactSpace X] (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) :
    CompactSpace Y ∧ Surjective f ∧ ∃ d, 1 ≤ d ∧ IsDegree f d := by
  have cl : IsClopen (range f) :=
    ⟨(isCompact_range hf.continuous).isClosed, (isOpenMap hf hn).isOpen_range⟩
  have all : range f = univ := cl.eq_univ (range_nonempty f)
  have sur : Surjective f := range_eq_univ.mp all
  refine ⟨⟨all ▸ isCompact_range hf.continuous⟩, sur, ?_⟩
  have lc : IsLocallyConstant fun q => ∑ᶠ p ∈ f ⁻¹' {q}, ram f p :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun q => locallyConstant hf hn q
  obtain ⟨p⟩ : Nonempty X := inferInstance
  refine ⟨∑ᶠ x ∈ f ⁻¹' {f p}, ram f x, ?_, fun q => ⟨fibre hf hn q,
    lc.apply_eq_of_preconnectedSpace _ _⟩⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (fibre hf hn (f p))]
  exact (ram_pos hf hn p).trans_le
    (Finset.single_le_sum (f := ram f) (fun _ _ => Nat.zero_le _) (by simp))

/-- Part (c): holomorphic functions are constant. -/
theorem constant [CompactSpace X] {h : X → ℂ} (hh : Holo h) : ∃ a, ∀ x, h x = a := by
  by_contra hn
  exact not_compactSpace_iff.mpr inferInstance (stepTwo hh hn).1

/-- Part (c): the numbers of the zeros and of the poles are equal to the degree. -/
theorem zerosPoles {F : X → OnePoint ℂ} (hF : Holo F) (hn : ¬ ∃ q, ∀ x, F x = q) {d : ℕ}
    (hd : IsDegree F d) :
    ∑ᶠ p ∈ F ⁻¹' {((0 : ℂ) : OnePoint ℂ)}, (ord (toC ∘ F) p).untop₀ = d ∧
      ∑ᶠ p ∈ F ⁻¹' {OnePoint.infty}, -(ord (toC ∘ F) p).untop₀ = d := by
  constructor
  · obtain ⟨fi, e⟩ := hd ((0 : ℂ) : OnePoint ℂ)
    rw [← e, finsum_mem_eq_finite_toFinset_sum _ fi, finsum_mem_eq_finite_toFinset_sum _ fi,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ord_zero (hF p) (by simpa using hp) (ram_pos hF hn p).ne']; rfl
  · obtain ⟨fi, e⟩ := hd OnePoint.infty
    rw [← e, finsum_mem_eq_finite_toFinset_sum _ fi, finsum_mem_eq_finite_toFinset_sum _ fi,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ord_infty (hF p) (by simpa using hp) (ram_pos hF hn p).ne', neg_eq_iff_eq_neg]; rfl

/-- geo.riemann-surfaces.degree.proof. Parts (a), (b) and (c) for a holomorphic map `f : X → Y`
of Riemann surfaces that is not constant; (c) is a statement on `X` alone. -/
theorem degree (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q) :
    ((∀ p, ∃! n : ℕ, 1 ≤ n ∧ ∃ u c, IsPower f p n u c) ∧ (∀ p, ∃ u c, IsPower f p (ram f p) u c) ∧
      ∀ x, ¬ AccPt x (𝓟 {p | 1 < ram f p})) ∧
    (CompactSpace X → CompactSpace Y ∧ Surjective f ∧
      ∃ d, 1 ≤ d ∧ ∀ q, (f ⁻¹' {q}).Finite ∧ ∑ᶠ p ∈ f ⁻¹' {q}, ram f p = d) ∧
    (CompactSpace X → (∀ h : X → ℂ, Holo h → ∃ a, ∀ x, h x = a) ∧
      ∀ F : X → OnePoint ℂ, Holo F → (¬ ∃ q, ∀ x, F x = q) →
        ∑ᶠ p ∈ F ⁻¹' {((0 : ℂ) : OnePoint ℂ)}, (ord (toC ∘ F) p).untop₀ =
          ∑ᶠ p ∈ F ⁻¹' {OnePoint.infty}, -(ord (toC ∘ F) p).untop₀) := by
  refine ⟨stepOne hf hn, fun _ => stepTwo hf hn, fun _ => ⟨fun h => constant, fun F hF hc => ?_⟩⟩
  obtain ⟨-, -, d, -, hd⟩ := stepTwo hF hc
  exact (zerosPoles hF hc hd).1.trans (zerosPoles hF hc hd).2.symm

end
end Arche.Lessons.RiemannSurfaces.Degree
