import Mathlib
import Arche.Lessons.Elliptic.ParallelogramResidue

/-!
The parallelograms `P_a` of a lattice, for `ana.elliptic.liouville.proof`. Each is a set of
representatives. A corner can be chosen such that the border avoids a given countable set, and a sum
over the points of `P_a` does not depend on `a` if the summands are periodic.
-/

open Filter Set Topology Complex
noncomputable section
namespace Arche.Lessons.Elliptic.GoodCorner
open ParallelogramResidue

variable {L : PeriodPair} {a a' z w : ℂ}

/-- The half open parallelogram `P_a = {a + sω₁ + tω₂ : 0 ≤ s, t < 1}`. -/
def cell (L : PeriodPair) (a : ℂ) : Set ℂ :=
  {z | ∃ s ∈ Ico (0:ℝ) 1, ∃ t ∈ Ico (0:ℝ) 1, z = a + s*L.ω₁ + t*L.ω₂}

/-- The real coordinates for the basis `ω₁, ω₂`. -/
def X (L : PeriodPair) : ℂ →ₗ[ℝ] ℝ := L.basis.coord 0
def Y (L : PeriodPair) : ℂ →ₗ[ℝ] ℝ := L.basis.coord 1

lemma coords (L : PeriodPair) (z : ℂ) : z = X L z * L.ω₁ + Y L z * L.ω₂ := by
  have := L.basis.sum_repr z
  rw [Fin.sum_univ_two] at this
  simpa [X, Y, real_smul] using this.symm

lemma coords_mk (s t : ℝ) : X L (s*L.ω₁ + t*L.ω₂) = s ∧ Y L (s*L.ω₁ + t*L.ω₂) = t := by
  have e : (s*L.ω₁ + t*L.ω₂ : ℂ) = s • L.basis 0 + t • L.basis 1 := by simp [real_smul]
  rw [e]
  simp only [X, Y, map_add, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

lemma coords_sub (s t : ℝ) :
    X L (a + s*L.ω₁ + t*L.ω₂ - a) = s ∧ Y L (a + s*L.ω₁ + t*L.ω₂ - a) = t := by
  rw [show a + s*L.ω₁ + t*L.ω₂ - a = s*L.ω₁ + t*L.ω₂ by ring]
  exact coords_mk s t

lemma coords_add (L : PeriodPair) (a z : ℂ) :
    z = a + X L (z-a) * L.ω₁ + Y L (z-a) * L.ω₂ := by
  linear_combination coords L (z-a)

lemma lattice_iff : w ∈ L.lattice ↔ ∃ m n : ℤ, X L w = m ∧ Y L w = n := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by exact_mod_cast coords_mk (L := L) m n⟩
  · rintro ⟨m, n, h, k⟩
    refine ⟨m, n, ?_⟩
    rw [coords L w, h, k]
    push_cast
    rfl

/-- The representative in `P_a`. -/
def rep (L : PeriodPair) (a z : ℂ) : ℂ :=
  a + (Int.fract (X L (z-a)) : ℝ) * L.ω₁ + (Int.fract (Y L (z-a)) : ℝ) * L.ω₂

lemma rep_mem (z : ℂ) : rep L a z ∈ cell L a :=
  ⟨_, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, _, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩

lemma rep_sub (z : ℂ) : rep L a z - z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨-⌊X L (z-a)⌋, -⌊Y L (z-a)⌋, ?_⟩
  have e := coords_add L a z
  have h1 : ((Int.fract (X L (z-a)) : ℝ) : ℂ) = X L (z-a) - (⌊X L (z-a)⌋ : ℂ) := by
    rw [Int.fract]; push_cast; rfl
  have h2 : ((Int.fract (Y L (z-a)) : ℝ) : ℂ) = Y L (z-a) - (⌊Y L (z-a)⌋ : ℂ) := by
    rw [Int.fract]; push_cast; rfl
  rw [rep, h1, h2]
  push_cast
  linear_combination e

/-- `P_a` contains only one point of each class. -/
lemma cell_unique (hz : z ∈ cell L a) (hw : w ∈ cell L a) (h : z - w ∈ L.lattice) : z = w := by
  obtain ⟨s, hs, t, ht, rfl⟩ := hz
  obtain ⟨s', hs', t', ht', rfl⟩ := hw
  obtain ⟨m, n, h1, h2⟩ := lattice_iff.mp h
  have e : a + s*L.ω₁ + t*L.ω₂ - (a + s'*L.ω₁ + t'*L.ω₂) =
      (s - s' : ℝ)*L.ω₁ + (t - t' : ℝ)*L.ω₂ := by push_cast; ring
  rw [e] at h1 h2
  rw [(coords_mk _ _).1] at h1
  rw [(coords_mk _ _).2] at h2
  have m0 : m = 0 := by
    have l : (-1:ℝ) < m := by linarith [hs.1, hs'.2]
    have r : (m:ℝ) < 1 := by linarith [hs.2, hs'.1]
    have l' : -1 < m := by exact_mod_cast l
    have r' : m < 1 := by exact_mod_cast r
    omega
  have n0 : n = 0 := by
    have l : (-1:ℝ) < n := by linarith [ht.1, ht'.2]
    have r : (n:ℝ) < 1 := by linarith [ht.2, ht'.1]
    have l' : -1 < n := by exact_mod_cast l
    have r' : n < 1 := by exact_mod_cast r
    omega
  rw [m0, Int.cast_zero, sub_eq_zero] at h1
  rw [n0, Int.cast_zero, sub_eq_zero] at h2
  rw [h1, h2]

/-- Every class has exactly one point in `P_a`. -/
theorem representatives (L : PeriodPair) (a z : ℂ) : ∃! p, p ∈ cell L a ∧ p - z ∈ L.lattice := by
  refine ⟨rep L a z, ⟨rep_mem z, rep_sub z⟩, fun p hp => cell_unique hp.1 (rep_mem z) ?_⟩
  simpa using sub_mem hp.2 (rep_sub (a := a) z)

/-- Equivalent points are exchanged when `P_a` is replaced by `P_a'`. -/
lemma exchange (a a' : ℂ) : BijOn (rep L a') (cell L a) (cell L a') := by
  refine ⟨fun z _ => rep_mem z, fun z hz w hw e => ?_, fun p hp => ?_⟩
  · refine cell_unique hz hw ?_
    have := sub_mem (rep_sub (L := L) (a := a') w) (rep_sub (a := a') z)
    rw [e] at this
    simpa using this
  · refine ⟨rep L a p, rep_mem p, cell_unique (rep_mem _) hp ?_⟩
    simpa using add_mem (rep_sub (L := L) (a := a') (rep L a p)) (rep_sub (a := a) p)

/-- The sum over the points of `P_a` of a periodic function does not depend on `a`. -/
lemma sum_exchange {M : Type*} [AddCommMonoid M] {φ : ℂ → M}
    (p : ∀ z, ∀ w ∈ L.lattice, φ (z+w) = φ z) (a a' : ℂ) :
    ∑ᶠ z ∈ cell L a, φ z = ∑ᶠ z ∈ cell L a', φ z := by
  refine finsum_mem_eq_of_bijOn (rep L a') (exchange a a') fun z _ => ?_
  have := p z _ (rep_sub (a := a') z)
  rw [← this]
  congr 1
  ring

/-! ### Sets without limit points -/

/-- `E` has no limit point. -/
def Sparse (E : Set ℂ) : Prop := ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ E

lemma Sparse.finite {E K : Set ℂ} (h : Sparse E) (hK : IsCompact K) : (E ∩ K).Finite := by
  by_contra k
  obtain ⟨z, -, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact k hK inter_subset_right
  have f := (accPt_iff_frequently_nhdsNE.mp acc)
  exact f ((h z).mono fun w hw hE => hw hE.1)

lemma Sparse.closed {E : Set ℂ} (h : Sparse E) : IsClosed E := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  filter_upwards [eventually_nhdsWithin_iff.mp (h z)] with w hw
  by_cases e : w = z
  · rwa [e]
  · exact hw e

lemma Sparse.countable {E : Set ℂ} (h : Sparse E) : E.Countable := by
  have : E = ⋃ n : ℕ, E ∩ Metric.closedBall 0 n := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff, exists_and_left]
    exact ⟨fun hz => ⟨hz, exists_nat_ge _⟩, fun hz => hz.1⟩
  rw [this]
  exact countable_iUnion fun n => (h.finite (isCompact_closedBall 0 n)).countable

lemma Sparse.mono {E F : Set ℂ} (h : Sparse F) (sub : E ⊆ F) : Sparse E :=
  fun z => (h z).mono fun _ hw k => hw (sub k)

lemma cell_closed : cell L a ⊆ closedPar a L.ω₁ L.ω₂ :=
  fun _ ⟨s, hs, t, ht, e⟩ => ⟨s, Ico_subset_Icc_self hs, t, Ico_subset_Icc_self ht, e⟩

lemma closed_compact (a u v : ℂ) : IsCompact (closedPar a u v) := by
  have : closedPar a u v = (fun p : ℝ × ℝ => a + p.1*u + p.2*v) '' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext z
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨s, hs, t, ht, rfl⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

lemma closed_convex (a u v : ℂ) : Convex ℝ (closedPar a u v) := by
  rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩ p q hp hq pq
  refine ⟨p*s + q*s', ?_, p*t + q*t', ?_, ?_⟩
  · exact (convex_Icc (0:ℝ) 1) hs hs' hp hq pq
  · exact (convex_Icc (0:ℝ) 1) ht ht' hp hq pq
  · have : (p:ℂ) + q = 1 := by exact_mod_cast pq
    simp only [real_smul]
    push_cast
    linear_combination a * this

lemma open_open (L : PeriodPair) (a : ℂ) : IsOpen (openPar a L.ω₁ L.ω₂) := by
  have : openPar a L.ω₁ L.ω₂ = {z | X L (z-a) ∈ Ioo 0 1} ∩ {z | Y L (z-a) ∈ Ioo 0 1} := by
    ext z
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      simp only [mem_inter_iff, mem_ofPred_eq, (coords_sub _ _).1, (coords_sub _ _).2]
      exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨_, hs, _, ht, coords_add L a z⟩
  rw [this]
  have cX : Continuous (X L) := (X L).continuous_of_finiteDimensional
  have cY : Continuous (Y L) := (Y L).continuous_of_finiteDimensional
  exact (isOpen_Ioo.preimage (cX.comp (by fun_prop))).inter
    (isOpen_Ioo.preimage (cY.comp (by fun_prop)))

lemma closed_cases {u v : ℂ} (h : z ∈ closedPar a u v) (n : z ∉ border a u v) :
    z ∈ openPar a u v := by
  obtain ⟨s, hs, t, ht, rfl⟩ := h
  have k : ¬ (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) := fun k => n ⟨s, hs, t, ht, k, rfl⟩
  push Not at k
  exact ⟨s, ⟨hs.1.lt_of_ne k.1.symm, hs.2.lt_of_ne k.2.1⟩,
    t, ⟨ht.1.lt_of_ne k.2.2.1.symm, ht.2.lt_of_ne k.2.2.2⟩, rfl⟩

/-- The choice of the corner. If the border of `P_a` contains a point of `E`, then a coordinate of
`a` is, up to `1`, a coordinate of a point of `E`. These are only countably many numbers. -/
lemma corner {E : Set ℂ} (h : E.Countable) (L : PeriodPair) :
    ∃ a, ∀ z ∈ border a L.ω₁ L.ω₂, z ∉ E := by
  let B : Set ℝ := X L '' E ∪ (fun z => X L z - 1) '' E ∪ (Y L '' E ∪ (fun z => Y L z - 1) '' E)
  have cB : B.Countable := ((h.image _).union (h.image _)).union ((h.image _).union (h.image _))
  obtain ⟨r, hr⟩ := (cB.dense_compl ℝ).nonempty
  refine ⟨r*L.ω₁ + r*L.ω₂, ?_⟩
  rintro z ⟨s, _, t, _, k, rfl⟩ hE
  have e : r*L.ω₁ + r*L.ω₂ + s*L.ω₁ + t*L.ω₂ = (r+s : ℝ)*L.ω₁ + (r+t : ℝ)*L.ω₂ := by
    push_cast; ring
  rw [e] at hE
  have h1 := (coords_mk (L := L) (r+s) (r+t)).1
  have h2 := (coords_mk (L := L) (r+s) (r+t)).2
  apply hr
  rcases k with rfl | rfl | rfl | rfl
  · exact .inl (.inl ⟨_, hE, by rw [h1, add_zero]⟩)
  · exact .inl (.inr ⟨_, hE, by simp only [h1]; ring⟩)
  · exact .inr (.inl ⟨_, hE, by rw [h2, add_zero]⟩)
  · exact .inr (.inr ⟨_, hE, by simp only [h2]; ring⟩)

/-- A convex open set around the closed parallelogram, in which `E` has no other points than those
inside the parallelogram. -/
lemma around {E : Set ℂ} (h : Sparse E) (b : ∀ z ∈ border a L.ω₁ L.ω₂, z ∉ E) :
    ∃ U, IsOpen U ∧ Convex ℝ U ∧ closedPar a L.ω₁ L.ω₂ ⊆ U ∧
      ∀ z ∈ U, z ∈ E → z ∈ openPar a L.ω₁ L.ω₂ := by
  have o : IsOpen (E \ openPar a L.ω₁ L.ω₂)ᶜ :=
    (h.closed.sdiff (open_open L a)).isOpen_compl
  obtain ⟨δ, hδ, sub⟩ := (closed_compact a L.ω₁ L.ω₂).exists_thickening_subset_open o
    fun z hz k => k.2 (closed_cases hz fun hb => b z hb k.1)
  refine ⟨_, Metric.isOpen_thickening, (closed_convex a _ _).thickening δ,
    Metric.self_subset_thickening hδ _, fun z hz hE => ?_⟩
  by_contra k
  exact sub hz ⟨hE, k⟩

/-! ### The numbering of the periods -/

/-- The same lattice with the periods in the other order. -/
def swap (L : PeriodPair) : PeriodPair where
  ω₁ := L.ω₂
  ω₂ := L.ω₁
  indep := by
    have := L.indep
    rw [LinearIndependent.pair_iff] at this ⊢
    exact fun s t h => (this t s (by rw [← h, add_comm])).symm

lemma swap_lattice : (swap L).lattice = L.lattice := by
  rw [PeriodPair.lattice, PeriodPair.lattice, swap, pair_comm]

lemma swap_cell : cell (swap L) a = cell L a := by
  ext z
  constructor <;> rintro ⟨s, hs, t, ht, rfl⟩ <;> exact ⟨t, ht, s, hs, by simp only [swap]; ring⟩

/-- One of the two orders makes the border run counterclockwise. -/
lemma orient (L : PeriodPair) : 0 < (L.ω₂/L.ω₁).im ∨ 0 < ((swap L).ω₂/(swap L).ω₁).im := by
  have i := LinearIndependent.pair_iff.mp L.indep
  have u0 : L.ω₁ ≠ 0 := fun k => by simpa using i 1 0 (by simp [k])
  have n : (L.ω₂/L.ω₁).im ≠ 0 := fun k => by
    have r : ((L.ω₂/L.ω₁).re : ℂ) = L.ω₂/L.ω₁ := Complex.ext (by simp) (by simp [k])
    have := i (-(L.ω₂/L.ω₁).re) 1 (by
      rw [real_smul, one_smul, ofReal_neg, r]
      field_simp
      ring)
    exact one_ne_zero this.2
  rcases n.lt_or_gt with k | k
  · right
    change 0 < (L.ω₁/L.ω₂).im
    rw [← inv_div, inv_im]
    exact div_pos (by linarith) (normSq_pos.mpr fun e => by simp [e] at k)
  · exact .inl k

end Arche.Lessons.Elliptic.GoodCorner
