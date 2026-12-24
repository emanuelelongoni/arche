import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

open Module Set Filter Topology

noncomputable section
namespace Arche.Lessons.LatticePolytopes.HalfOpen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {N : ℕ} (w : Fin N → V)

/-- The cone of all combinations with coefficients `≥ 0`. -/
def cone : Set V := {x | ∃ a : Fin N → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • w i = x}

/-- A base is a set of indices whose vectors are a basis of `V`. -/
def IsBase (I : Finset (Fin N)) : Prop :=
  LinearIndependent ℝ (fun i : I => w i) ∧ Submodule.span ℝ (range fun i : I => w i) = ⊤

open Classical in
/-- The coordinates in a base, extended by `0` to the other indices. -/
def crd (I : Finset (Fin N)) : V →ₗ[ℝ] (Fin N → ℝ) :=
  if h : IsBase w I then
    LinearMap.pi fun i => if hi : i ∈ I then (Basis.mk h.1 h.2.ge).coord ⟨i, hi⟩ else 0
  else 0

/-- No coordinate of `y` in any base is `0`. -/
def Generic (y : V) : Prop := ∀ I, IsBase w I → ∀ i ∈ I, crd w I y i ≠ 0

/-- The indices with a negative coordinate, and the others. -/
def neg (I : Finset (Fin N)) (y : V) : Finset (Fin N) := {i ∈ I | crd w I y i < 0}
def pos (I : Finset (Fin N)) (y : V) : Finset (Fin N) := {i ∈ I | ¬ crd w I y i < 0}

/-- The cone over `(w i)`, `i ∈ I`, without the walls that belong to `A`. -/
def half (I A : Finset (Fin N)) : Set V :=
  {x | ∃ a : Fin N → ℝ, (∀ i ∈ I, 0 ≤ a i) ∧ (∀ i ∈ A, 0 < a i) ∧ ∑ i ∈ I, a i • w i = x}

variable {w}

lemma neg_subset (I : Finset (Fin N)) (y : V) : neg w I y ⊆ I := Finset.filter_subset _ _
lemma pos_subset (I : Finset (Fin N)) (y : V) : pos w I y ⊆ I := Finset.filter_subset _ _

lemma crd_off {I : Finset (Fin N)} {i : Fin N} (hi : i ∉ I) (x : V) : crd w I x i = 0 := by
  unfold crd; split_ifs <;> simp [hi]

lemma crd_sum {I : Finset (Fin N)} (h : IsBase w I) (x : V) :
    ∑ i ∈ I, crd w I x i • w i = x := by
  rw [← Finset.sum_coe_sort]
  have := (Basis.mk h.1 h.2.ge).sum_repr x
  simpa [crd, h] using this

lemma crd_eq {I : Finset (Fin N)} (h : IsBase w I) (a : Fin N → ℝ) {x : V}
    (e : ∑ i ∈ I, a i • w i = x) {i : Fin N} (hi : i ∈ I) : crd w I x i = a i := by
  have e2 : ∑ j : I, (crd w I x j - a j) • w j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_coe_sort I (fun j => crd w I x j • w j),
      Finset.sum_coe_sort I (fun j => a j • w j), crd_sum h, e, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.1 _ e2 ⟨i, hi⟩)

lemma mem_half {I A : Finset (Fin N)} (h : IsBase w I) (hA : A ⊆ I) (x : V) :
    x ∈ half w I A ↔ (∀ i ∈ I, 0 ≤ crd w I x i) ∧ ∀ i ∈ A, 0 < crd w I x i := by
  constructor
  · rintro ⟨a, h0, h1, e⟩
    exact ⟨fun i hi => (crd_eq h a e hi).symm ▸ h0 i hi,
      fun i hi => (crd_eq h a e (hA hi)).symm ▸ h1 i hi⟩
  · rintro ⟨h0, h1⟩
    exact ⟨_, h0, h1, crd_sum h x⟩

lemma sum_ext {I : Finset (Fin N)} {a : Fin N → ℝ} (h : ∀ i ∉ I, a i = 0) :
    ∑ i, a i • w i = ∑ i ∈ I, a i • w i :=
  (Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by rw [h i hi, zero_smul]).symm

lemma mem_cone_of_crd {I : Finset (Fin N)} (h : IsBase w I) {x : V}
    (hx : ∀ i ∈ I, 0 ≤ crd w I x i) : x ∈ cone w := by
  refine ⟨crd w I x, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ I
    · exact hx i hi
    · exact (crd_off hi x).ge
  · rw [sum_ext fun i hi => crd_off hi x, crd_sum h]

lemma cone_add {x y : V} (hx : x ∈ cone w) (hy : y ∈ cone w) : x + y ∈ cone w := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, fun i => add_nonneg (ha i) (hb i), by simp [add_smul, Finset.sum_add_distrib]⟩

lemma cone_smul {x : V} {s : ℝ} (hs : 0 ≤ s) (hx : x ∈ cone w) : s • x ∈ cone w := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨s • a, fun i => mul_nonneg hs (ha i), by simp [Finset.smul_sum, mul_smul]⟩

/-- Independent vectors can be completed to a base. -/
lemma complete (gen : Submodule.span ℝ (range w) = ⊤) (J : Finset (Fin N))
    (hJ : LinearIndependent ℝ fun i : J => w i) : ∃ I, J ⊆ I ∧ IsBase w I := by
  classical
  obtain ⟨T, -, hT, hs, hi⟩ := exists_linearIndepOn_extension (K := ℝ) (v := w)
    (s := (J : Set (Fin N))) (t := univ) hJ (subset_univ _)
  refine ⟨T.toFinite.toFinset, fun i hi => by simpa using hT (Finset.mem_coe.mpr hi), ?_, ?_⟩
  · have hh : LinearIndepOn ℝ w (T.toFinite.toFinset : Set (Fin N)) := by simpa using hi
    exact hh
  · rw [eq_top_iff, ← gen, Submodule.span_le, ← image_univ]
    refine hs.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, by simpa using hi⟩, rfl⟩

/-- A relation between the vectors with `a i > 0` that has a positive entry allows a small step
without negative entries. -/
lemma small_step (a c : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, a i = 0 → 0 ≤ c i) :
    ∃ s > 0, ∀ i, 0 ≤ a i + s * c i := by
  have : ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ a i + s * c i := by
    intro i
    rcases (ha i).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← h, zero_add]; exact mul_nonneg (le_of_lt hs) (hc i h.symm)
    · have ct : ContinuousAt (fun s : ℝ => a i + s * c i) 0 := by fun_prop
      have := ct.eventually (lt_mem_nhds (a := 0) (by simpa using h))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun s hs => le_of_lt hs
  obtain ⟨s, hs, h⟩ := ((eventually_all.mpr this).and self_mem_nhdsWithin).exists
  exact ⟨s, h, hs⟩

/-- Step 1, the shorter combination: fewest positive coefficients gives independent vectors. -/
lemma fewest {y : V} (hy : y ∈ cone w) : ∃ (a : Fin N → ℝ) (J : Finset (Fin N)),
    (∀ i ∈ J, 0 < a i) ∧ (∀ i ∉ J, a i = 0) ∧ ∑ i, a i • w i = y ∧
      LinearIndependent ℝ fun i : J => w i := by
  classical
  let supp (a : Fin N → ℝ) : Finset (Fin N) := {i | 0 < a i}
  let S := {a : Fin N → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i • w i = y}
  have hS : S.Nonempty := hy
  obtain ⟨a, ⟨h0, e⟩, hmin⟩ : ∃ a ∈ S, ∀ b ∈ S, (supp a).card ≤ (supp b).card := by
    obtain ⟨a, ha, h⟩ := (InvImage.wf (fun a => (supp a).card) wellFounded_lt).has_min S hS
    exact ⟨a, ha, fun b hb => not_lt.mp (h b hb)⟩
  have off : ∀ i ∉ supp a, a i = 0 := fun i hi =>
    le_antisymm (by simpa [supp] using hi) (h0 i)
  refine ⟨a, supp a, fun i hi => by simpa [supp] using hi, off, e, ?_⟩
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg, ⟨i0, hi0⟩, hne⟩ := hdep
  -- extend the relation by `0`, and make one entry positive
  obtain ⟨c, hcoff, hc, i1, hi1⟩ : ∃ c : Fin N → ℝ, (∀ i ∉ supp a, c i = 0) ∧
      ∑ i, c i • w i = 0 ∧ ∃ i, 0 < c i := by
    let c : Fin N → ℝ := fun i => if h : i ∈ supp a then g ⟨i, h⟩ else 0
    have c0 : ∀ i ∉ supp a, c i = 0 := fun i hi => by simp [c, hi]
    have cs : ∑ i, c i • w i = 0 := by
      rw [sum_ext c0, ← Finset.sum_coe_sort]
      simpa [c] using hg
    have cn : c i0 ≠ 0 := by simpa [c, hi0] using hne
    rcases lt_or_gt_of_ne cn with h | h
    · exact ⟨-c, fun i hi => by simp [c0 i hi], by simp [cs], i0, by simpa using h⟩
    · exact ⟨c, c0, cs, i0, h⟩
  -- the largest `s` with all `a i - s c i ≥ 0`
  let T : Finset (Fin N) := {i | 0 < c i}
  obtain ⟨k, hk, hkmin⟩ := T.exists_min_image (fun i => a i / c i) ⟨i1, by simpa [T] using hi1⟩
  have hck : 0 < c k := by simpa [T] using hk
  have hka : k ∈ supp a := by
    by_contra h
    exact hck.ne' (hcoff k h)
  let s := a k / c k
  have hs : 0 ≤ s := div_nonneg (h0 k) hck.le
  have hb : ∀ i, 0 ≤ a i - s * c i := by
    intro i
    by_cases hi : 0 < c i
    · have := hkmin i (by simpa [T] using hi)
      have := (le_div_iff₀ hi).mp this
      linarith
    · have := mul_nonneg hs (neg_nonneg.mpr (not_lt.mp hi))
      linarith [h0 i]
  have mem : (fun i => a i - s * c i) ∈ S := by
    refine ⟨hb, ?_⟩
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, e]
    simp
  refine absurd (hmin _ mem) (not_le.mpr (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun h => ?_⟩
  · by_contra hn
    have : 0 < a i - s * c i := by simpa [supp] using hi
    rw [hcoff i hn, off i hn] at this
    simp at this
  · rw [← h] at hka
    have : 0 < a k - s * c k := by simpa [supp] using hka
    rw [div_mul_cancel₀ _ hck.ne'] at this
    simp at this

variable [FiniteDimensional ℝ V]

lemma crd_cont (I : Finset (Fin N)) (i : Fin N) : Continuous fun x : V => crd w I x i :=
  ((LinearMap.proj i).comp (crd w I)).continuous_of_finiteDimensional

/-- A combination of a base with positive coefficients is an interior point. -/
lemma pos_interior {I : Finset (Fin N)} (h : IsBase w I) {x : V}
    (hx : ∀ i ∈ I, 0 < crd w I x i) : x ∈ interior (cone w) := by
  refine mem_interior.mpr ⟨{x | ∀ i ∈ I, 0 < crd w I x i},
    fun z hz => mem_cone_of_crd h fun i hi => (hz i hi).le, ?_, hx⟩
  have : {x : V | ∀ i ∈ I, 0 < crd w I x i} = ⋂ i ∈ I, {x | 0 < crd w I x i} := by ext; simp
  rw [this]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (crd_cont I i)

/-- Step 1: there are generic points in the cone. -/
lemma exists_generic (gen : Submodule.span ℝ (range w) = ⊤) : ∃ y ∈ cone w, Generic w y := by
  classical
  -- the cone over one basis has interior points
  obtain ⟨I, -, hI⟩ := complete gen ∅ (linearIndependent_empty_type)
  have ne : (interior (cone w)).Nonempty := by
    refine ⟨∑ i ∈ I, (1:ℝ) • w i, pos_interior hI fun i hi => ?_⟩
    rw [crd_eq hI (fun _ => 1) rfl hi]; exact one_pos
  -- each of the finitely many walls is a proper subspace, so its complement is open and dense
  let U (p : {p : Finset (Fin N) × Fin N // IsBase w p.1 ∧ p.2 ∈ p.1}) : Set V :=
    {x | crd w p.1.1 x p.1.2 ≠ 0}
  have hU : Dense (⋂ p, U p) := by
    refine dense_iInter_of_isOpen (fun p => isOpen_ne_fun (crd_cont _ _) continuous_const) ?_
    rintro ⟨⟨J, j⟩, hJ, hj⟩
    let W := LinearMap.ker ((LinearMap.proj j).comp (crd w J))
    have hW : U ⟨⟨J, j⟩, hJ, hj⟩ = (W : Set V)ᶜ := by ext; simp [U, W]
    rw [hW, ← interior_eq_empty_iff_dense_compl]
    by_contra hn
    have top := W.eq_top_of_nonempty_interior' (ne_empty_iff_nonempty.mp hn)
    have mem : w j ∈ W := top ▸ Submodule.mem_top
    have : crd w J (w j) j = 1 := by
      have := crd_eq hJ (Pi.single j 1) (x := w j) (by
        rw [Finset.sum_eq_single j] <;> simp +contextual [hj]) hj
      simpa using this
    have h0 : crd w J (w j) j = 0 := by simpa [W] using mem
    linarith
  obtain ⟨y, hy, hyU⟩ := hU.inter_open_nonempty _ isOpen_interior ne
  exact ⟨y, interior_subset hy, fun J hJ j hj => mem_iInter.mp hyU ⟨⟨J, j⟩, hJ, hj⟩⟩

/-- Step 1: every generic point of the cone is an interior point. -/
lemma generic_interior (gen : Submodule.span ℝ (range w) = ⊤) {y : V} (hy : y ∈ cone w)
    (hg : Generic w y) : y ∈ interior (cone w) := by
  obtain ⟨a, J, h1, h0, e, li⟩ := fewest hy
  obtain ⟨I, hJI, hI⟩ := complete gen J li
  have ha : ∀ i ∈ I, crd w I y i = a i := fun i hi =>
    crd_eq hI a (by rw [← sum_ext (I := I) fun i hi => h0 i fun h => hi (hJI h)]; exact e) hi
  refine pos_interior hI fun i hi => ?_
  have := hg I hI i hi
  rw [ha i hi] at this ⊢
  by_contra hn
  exact this (h0 i fun h => hn (h1 i h))

/-- `b` comes before `a` in the order of the dictionary. -/
def Before (b a : Fin N → ℝ) : Prop := ∃ i, (∀ j < i, b j = a j) ∧ b i < a i

/-- A nonempty compact set of tuples has a first element. -/
lemma exists_first {S : Set (Fin N → ℝ)} (hc : IsCompact S) (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ Before b a := by
  have key : ∀ k : ℕ, ∃ T ⊆ S, IsCompact T ∧ T.Nonempty ∧
      (∀ a ∈ T, ∀ b ∈ S, (∀ j : Fin N, j.val < k → b j = a j) → b ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ S, ∀ i : Fin N, i.val < k → (∀ j < i, b j = a j) → a i ≤ b i := by
    intro k
    induction k with
    | zero => exact ⟨S, subset_rfl, hc, hne, fun a _ b hb _ => hb, by simp⟩
    | succ k ih =>
      obtain ⟨T, hTS, hT, hTn, hcl, hmin⟩ := ih
      by_cases hk : k < N
      · let q : Fin N := ⟨k, hk⟩
        obtain ⟨m, hm, hmm⟩ := hT.exists_isMinOn hTn (continuous_apply q).continuousOn
        refine ⟨T ∩ {a | a q = m q}, inter_subset_left.trans hTS,
          hT.inter_right (isClosed_eq (continuous_apply q) continuous_const), ⟨m, hm, rfl⟩, ?_, ?_⟩
        · rintro a ⟨ha, haq⟩ b hb hab
          exact ⟨hcl a ha b hb fun j hj => hab j (by omega), (hab q (by simp [q])).trans haq⟩
        · rintro a ⟨ha, haq⟩ b hb i hi hab
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact hmin a ha b hb i h hab
          · have hiq : i = q := Fin.ext h
            rw [hiq] at hab ⊢
            rw [show a q = m q from haq]
            exact hmm (hcl a ha b hb fun j hj => hab j (by rw [Fin.lt_def]; omega))
      · exact ⟨T, hTS, hT, hTn, fun a ha b hb hab => hcl a ha b hb fun j hj => hab j (by omega),
          fun a ha b hb i _ => hmin a ha b hb i (by omega)⟩
  obtain ⟨T, hTS, -, ⟨a, ha⟩, -, h⟩ := key N
  exact ⟨a, hTS ha, fun b hb ⟨i, hj, hi⟩ => (h a ha b hb i i.2 hj).not_gt hi⟩

/-- All ways to write `x`. -/
def ways (w : Fin N → V) (x : V) : Set (Fin N → ℝ) := {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i • w i = x}

/-- `a` is the first way to write `x`. -/
def First (w : Fin N → V) (x : V) (a : Fin N → ℝ) : Prop :=
  a ∈ ways w x ∧ ∀ b ∈ ways w x, ¬ Before b a

lemma before_total {a b : Fin N → ℝ} (h : a ≠ b) : Before a b ∨ Before b a := by
  classical
  let D : Finset (Fin N) := {i | a i ≠ b i}
  have hD : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, by simpa [D] using hi⟩
  have hm : a (D.min' hD) ≠ b (D.min' hD) := by simpa [D] using D.min'_mem hD
  have hj : ∀ j < D.min' hD, a j = b j := by
    intro j hj
    by_contra hn
    exact (D.min'_le j (by simpa [D] using hn)).not_gt hj
  rcases lt_or_gt_of_ne hm with h | h
  · exact .inl ⟨_, hj, h⟩
  · exact .inr ⟨_, fun j hjj => (hj j hjj).symm, h⟩

omit [FiniteDimensional ℝ V] in
lemma First.unique {x : V} {a b : Fin N → ℝ} (ha : First w x a) (hb : First w x b) : a = b := by
  by_contra h
  rcases before_total h with h | h
  · exact hb.2 a ha.1 h
  · exact ha.2 b hb.1 h

omit [FiniteDimensional ℝ V] in
/-- The common argument of steps 2 and 3: a relation that lowers the first changed coefficient
and is `≥ 0` where the coefficients of the first way are `0` cannot exist. -/
lemma no_relation {x : V} {a c : Fin N → ℝ} (ha : First w x a) (hc : ∑ i, c i • w i = 0)
    (h0 : ∀ i, a i = 0 → 0 ≤ c i) : ¬ Before c 0 := by
  rintro ⟨i, hj, hi⟩
  obtain ⟨s, hs, hp⟩ := small_step a c ha.1.1 h0
  refine ha.2 (fun i => a i + s * c i) ⟨hp, ?_⟩ ⟨i, fun j h => ?_, ?_⟩
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc, ha.1.2]
    simp
  · simp [hj j h]
  · have : s * c i < 0 := mul_neg_of_pos_of_neg hs hi
    dsimp only; linarith

omit [FiniteDimensional ℝ V] in
/-- Step 2: there is a first way. -/
lemma exists_first_way {h : V →ₗ[ℝ] ℝ} (hw : ∀ i, h (w i) = 1) {x : V} (hx : x ∈ cone w) :
    ∃ a, First w x a := by
  have cl : IsClosed (ways w x) := by
    have : ways w x = (⋂ i, {a | 0 ≤ a i}) ∩ {a | ∑ i, a i • w i = x} := by
      ext; simp [ways]
    rw [this]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have bd : ways w x ⊆ Icc 0 (fun _ => h x) := by
    rintro a ⟨h0, e⟩
    refine ⟨h0, fun i => ?_⟩
    have : h x = ∑ i, a i := by simp [← e, hw]
    rw [this]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  exact exists_first (isCompact_Icc.of_isClosed_subset cl bd) hx

omit [FiniteDimensional ℝ V] in
/-- Step 2: the vectors with positive coefficient in the first way are independent. -/
lemma first_independent {x : V} {a : Fin N → ℝ} (ha : First w x a) (J : Finset (Fin N))
    (hJ : ∀ i ∈ J, a i ≠ 0) : LinearIndependent ℝ fun i : J => w i := by
  classical
  rw [Fintype.linearIndependent_iff]
  by_contra hdep
  push Not at hdep
  obtain ⟨g, hg, ⟨i0, hi0⟩, hne⟩ := hdep
  let c : Fin N → ℝ := fun i => if h : i ∈ J then g ⟨i, h⟩ else 0
  have c0 : ∀ i ∉ J, c i = 0 := fun i hi => by simp [c, hi]
  have cs : ∑ i, c i • w i = 0 := by
    rw [sum_ext c0, ← Finset.sum_coe_sort]
    simpa [c] using hg
  have cz : ∀ i, a i = 0 → c i = 0 := fun i hi => c0 i fun h => hJ i h hi
  have cn : c ≠ 0 := fun h => hne (by simpa [c, hi0] using congrFun h i0)
  rcases before_total cn with h | ⟨i, hj, hi⟩
  · exact no_relation ha cs (fun i hi => (cz i hi).ge) h
  · refine no_relation (c := -c) ha (by simp [cs]) (fun i hi => by simp [cz i hi]) ⟨i, ?_, ?_⟩
    · intro j h; simpa using (hj j h).symm
    · simpa using hi

open Classical in
/-- Step 3: the bases that occur as the set of positive coefficients of a first way. -/
def bases (w : Fin N → V) : Finset (Finset (Fin N)) :=
  {I | IsBase w I ∧ ∃ x a, First w x a ∧ ∀ i, i ∈ I ↔ 0 < a i}

omit [FiniteDimensional ℝ V] in
/-- Step 3: for such a base every combination with coefficients `≥ 0` is a first way. -/
lemma first_of_base {I : Finset (Fin N)} (hI : I ∈ bases w) {m : Fin N → ℝ}
    (h0 : ∀ i, 0 ≤ m i) (hoff : ∀ i ∉ I, m i = 0) : First w (∑ i, m i • w i) m := by
  classical
  obtain ⟨-, x, a, ha, hIa⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨⟨h0, rfl⟩, fun b hb ⟨i, hj, hi⟩ => ?_⟩
  refine no_relation (c := b - m) ha ?_ (fun i hi => ?_) ⟨i, fun j h => ?_, ?_⟩
  · simp [sub_smul, Finset.sum_sub_distrib, hb.2]
  · have : i ∉ I := fun h => ((hIa i).mp h).ne' hi
    simpa [hoff i this] using hb.1 i
  · simp [hj j h]
  · simpa using hi

omit [FiniteDimensional ℝ V] in
/-- Step 4: a generic point of the cone lies in exactly one open cone `Δ_I`. -/
lemma unique_open {h : V →ₗ[ℝ] ℝ} (hw : ∀ i, h (w i) = 1)
    (gen : Submodule.span ℝ (range w) = ⊤) {x : V} (hx : x ∈ cone w) (hg : Generic w x) :
    ∃ I ∈ bases w, ∀ i ∈ I, 0 < crd w I x i := by
  classical
  obtain ⟨a, ha⟩ := exists_first_way hw hx
  let J : Finset (Fin N) := {i | 0 < a i}
  have hJ : ∀ i, i ∈ J ↔ 0 < a i := fun i => by simp [J]
  have hoff : ∀ i ∉ J, a i = 0 := fun i hi =>
    le_antisymm (not_lt.mp fun h => hi ((hJ i).mpr h)) (ha.1.1 i)
  obtain ⟨I, hJI, hI⟩ := complete gen J (first_independent ha J fun i hi => ((hJ i).mp hi).ne')
  have hc : ∀ i ∈ I, crd w I x i = a i := fun i hi =>
    crd_eq hI a (by rw [← sum_ext fun i hi => hoff i fun h => hi (hJI h), ha.1.2]) hi
  have hIJ : I = J := by
    refine Finset.Subset.antisymm (fun i hi => ?_) hJI
    by_contra hn
    exact hg I hI i hi ((hc i hi).trans (hoff i hn))
  exact ⟨I, by simp only [bases, Finset.mem_filter, Finset.mem_univ, true_and]
               exact ⟨hI, x, a, ha, fun i => hIJ ▸ hJ i⟩,
    fun i hi => (hc i hi).symm ▸ (hJ i).mp (hIJ ▸ hi)⟩

omit [FiniteDimensional ℝ V] in
lemma isBase_of_mem {I : Finset (Fin N)} (hI : I ∈ bases w) : IsBase w I := by
  classical
  exact (Finset.mem_filter.mp hI).2.1

omit [FiniteDimensional ℝ V] in
lemma open_disjoint {I J : Finset (Fin N)} (hI : I ∈ bases w) (hJ : J ∈ bases w) {x : V}
    (h1 : ∀ i ∈ I, 0 < crd w I x i) (h2 : ∀ i ∈ J, 0 < crd w J x i) : I = J := by
  have key {I : Finset (Fin N)} (hI : I ∈ bases w) (h1 : ∀ i ∈ I, 0 < crd w I x i) :
      First w x (crd w I x) := by
    have := first_of_base hI (m := crd w I x) (fun i => by
      by_cases hi : i ∈ I
      · exact (h1 i hi).le
      · exact (crd_off hi x).ge) fun i hi => crd_off hi x
    rwa [sum_ext fun i hi => crd_off hi x, crd_sum (isBase_of_mem hI)] at this
  have e := (key hI h1).unique (key hJ h2)
  ext i
  constructor <;> intro hi <;> by_contra hn
  · have := h1 i hi
    rw [e, crd_off hn] at this; exact this.false
  · have := h2 i hi
    rw [← e, crd_off hn] at this; exact this.false

omit [FiniteDimensional ℝ V] in
/-- The push `x + s z` of steps 4 and 5, for `z = y` and `z = -y`: for all small `s > 0` it is
generic, and it lies in `Δ_I` exactly if `x` lies in the cone over `I` without the walls that `z`
leaves. -/
lemma push {z : V} (hz : Generic w z) (x : V) : ∀ᶠ s in 𝓝[>] (0:ℝ), Generic w (x + s • z) ∧
    ∀ I, IsBase w I → ((∀ i ∈ I, 0 < crd w I (x + s • z) i) ↔ x ∈ half w I (neg w I z)) := by
  classical
  have key : ∀ I : Finset (Fin N), ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ), IsBase w I → i ∈ I →
      crd w I (x + s • z) i ≠ 0 ∧ (0 < crd w I (x + s • z) i ↔
        0 ≤ crd w I x i ∧ (crd w I z i < 0 → 0 < crd w I x i)) := by
    intro I i
    by_cases h : IsBase w I ∧ i ∈ I
    swap
    · exact Eventually.of_forall fun s h1 h2 => absurd ⟨h1, h2⟩ h
    have e (s : ℝ) : crd w I (x + s • z) i = crd w I x i + s * crd w I z i := by simp
    simp only [e]
    have hn := hz I h.1 i h.2
    have ct : ContinuousAt (fun s : ℝ => crd w I x i + s * crd w I z i) 0 := by fun_prop
    rcases lt_trichotomy (crd w I x i) 0 with hx | hx | hx
    · have := (ct.eventually_lt continuousAt_const (by simpa using hx)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [this] with s hs _ _
      exact ⟨hs.ne, iff_of_false hs.not_gt fun h => h.1.not_gt hx⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs _ _
      have hs : 0 < s := hs
      rw [hx, zero_add]
      refine ⟨mul_ne_zero hs.ne' hn, ?_⟩
      rw [mul_pos_iff_of_pos_left hs]
      constructor
      · exact fun h => ⟨le_rfl, fun h' => absurd h h'.not_gt⟩
      · exact fun h => (lt_or_gt_of_ne hn).resolve_left fun h' => (h.2 h').false
    · have := (continuousAt_const.eventually_lt ct (by simpa using hx)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      filter_upwards [this] with s hs _ _
      exact ⟨hs.ne', iff_of_true hs ⟨hx.le, fun _ => hx⟩⟩
  filter_upwards [eventually_all.mpr fun I => eventually_all.mpr (key I)] with s hs
  refine ⟨fun I hI i hi => (hs I i hI hi).1, fun I hI => ?_⟩
  rw [mem_half hI (neg_subset I z)]
  constructor
  · intro h
    refine ⟨fun i hi => ((hs I i hI hi).2.mp (h i hi)).1, fun i hi => ?_⟩
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hi
    exact ((hs I i hI hi).2.mp (h i hi)).2 hn
  · intro h i hi
    exact (hs I i hI hi).2.mpr ⟨h.1 i hi, fun hn => h.2 i (Finset.mem_filter.mpr ⟨hi, hn⟩)⟩

omit [FiniteDimensional ℝ V] in
lemma generic_neg {y : V} (hy : Generic w y) : Generic w (-y) := fun I hI i hi => by
  simpa using hy I hI i hi

omit [FiniteDimensional ℝ V] in
lemma neg_neg_eq {y : V} (hy : Generic w y) {I : Finset (Fin N)} (hI : IsBase w I) :
    neg w I (-y) = pos w I y := by
  refine Finset.filter_congr fun i hi => ?_
  have := hy I hI i hi
  simp only [map_neg, Pi.neg_apply, neg_lt_zero, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h this.symm⟩

omit [FiniteDimensional ℝ V] in
/-- Steps 4 and 5 together: if membership in `X` is membership of the push in the cone, then `X`
is the disjoint union of the pieces. -/
lemma pieces {h : V →ₗ[ℝ] ℝ} (hw : ∀ i, h (w i) = 1) (gen : Submodule.span ℝ (range w) = ⊤)
    {z : V} (hz : Generic w z) (X : Set V)
    (hX : ∀ x ∈ X, ∀ᶠ s in 𝓝[>] (0:ℝ), x + s • z ∈ cone w)
    (hX' : ∀ x, (∀ᶠ s in 𝓝[>] (0:ℝ), x + s • z ∈ cone w) → x ∈ X) :
    X = ⋃ I ∈ bases w, half w I (neg w I z) ∧
      (bases w : Set (Finset (Fin N))).PairwiseDisjoint fun I => half w I (neg w I z) := by
  constructor
  · ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨s, h1, h2, h3⟩ := ((hX x hx).and (push hz x)).exists
      obtain ⟨I, hI, hp⟩ := unique_open hw gen h1 h2
      exact ⟨I, hI, (h3 I (isBase_of_mem hI)).mp hp⟩
    · rintro ⟨I, hI, hx⟩
      refine hX' x ?_
      filter_upwards [push hz x] with s hs
      exact mem_cone_of_crd (isBase_of_mem hI) fun i hi =>
        ((hs.2 I (isBase_of_mem hI)).mpr hx i hi).le
  · intro I hI J hJ hne
    refine disjoint_left.mpr fun x h1 h2 => hne ?_
    obtain ⟨s, -, hs⟩ := (push hz x).exists
    exact open_disjoint hI hJ ((hs I (isBase_of_mem hI)).mpr h1)
      ((hs J (isBase_of_mem hJ)).mpr h2)

/-- geo.lattice-polytopes.half-open.proof. -/
theorem halfOpen (h : V →ₗ[ℝ] ℝ) (hw : ∀ i, h (w i) = 1)
    (gen : Submodule.span ℝ (range w) = ⊤) (hD : 1 ≤ finrank ℝ V) :
    ((∃ y ∈ cone w, Generic w y) ∧ ∀ y ∈ cone w, Generic w y → y ∈ interior (cone w)) ∧
    ∃ B : Finset (Finset (Fin N)), (∀ I ∈ B, IsBase w I) ∧ ∀ y ∈ cone w, Generic w y →
      (cone w = ⋃ I ∈ B, half w I (neg w I y)) ∧
      (B : Set (Finset (Fin N))).PairwiseDisjoint (fun I => half w I (neg w I y)) ∧
      (interior (cone w) = ⋃ I ∈ B, half w I (pos w I y)) ∧
      (B : Set (Finset (Fin N))).PairwiseDisjoint (fun I => half w I (pos w I y)) ∧
      ∀ I ∈ B, (pos w I y).Nonempty := by
  refine ⟨⟨exists_generic gen, fun y => generic_interior gen⟩, bases w,
    fun I => isBase_of_mem, fun y hy hg => ?_⟩
  have hyi := generic_interior gen hy hg
  -- Step 4
  obtain ⟨c1, c2⟩ := pieces hw gen hg (cone w)
    (fun x hx => by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact cone_add hx (cone_smul (le_of_lt hs) hy))
    (fun x hx => by
      obtain ⟨s, h1, h2⟩ := (hx.and (push hg x)).exists
      obtain ⟨I, hI, hp⟩ := unique_open hw gen h1 h2.1
      have := (h2.2 I (isBase_of_mem hI)).mp hp
      rw [mem_half (isBase_of_mem hI) (neg_subset I y)] at this
      exact mem_cone_of_crd (isBase_of_mem hI) this.1)
  -- Step 5
  obtain ⟨i1, i2⟩ := pieces hw gen (generic_neg hg) (interior (cone w))
    (fun x hx => by
      have ct : ContinuousAt (fun s : ℝ => x + s • (-y)) 0 := by fun_prop
      have := ct.eventually (isOpen_interior.mem_nhds (by simpa using hx))
      exact (this.filter_mono nhdsWithin_le_nhds).mono fun s hs => interior_subset hs)
    (fun x hx => by
      obtain ⟨s, h1, h2⟩ := (hx.and self_mem_nhdsWithin).exists
      have hs : (0:ℝ) < s := h2
      refine mem_interior.mpr ⟨(fun u => s⁻¹ • (u - (x + s • -y))) ⁻¹' interior (cone w),
        fun u hu => ?_, isOpen_interior.preimage (by fun_prop), ?_⟩
      · have := cone_add h1 (cone_smul hs.le (interior_subset hu))
        simpa [smul_inv_smul₀ hs.ne'] using this
      · have : s⁻¹ • (x - (x + s • -y)) = y := by
          rw [smul_neg, sub_add_cancel_left, neg_neg, inv_smul_smul₀ hs.ne']
        simpa only [mem_preimage, this] using hyi)
  have hnp : ∀ I ∈ bases w, half w I (neg w I (-y)) = half w I (pos w I y) := fun I hI => by
    rw [neg_neg_eq hg (isBase_of_mem hI)]
  refine ⟨c1, c2, ?_, ?_, fun I hI => ?_⟩
  · rw [i1]; exact iUnion₂_congr hnp
  · intro I hI J hJ hne
    have := i2 hI hJ hne
    simpa only [Function.onFun, hnp I hI, hnp J hJ] using this
  · -- `I⁺` is not empty, since `h y ≥ 0`
    have hb := isBase_of_mem hI
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, pos, Finset.filter_eq_empty_iff] at hn
    have hIn : I.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have : (⊤ : Submodule ℝ V) = ⊥ := by
        rw [← hb.2]; subst h0; simp
      have : finrank ℝ V = 0 := by rw [← finrank_top, this, finrank_bot]
      omega
    have e : h y = ∑ i ∈ I, crd w I y i := by
      conv_lhs => rw [← crd_sum hb y]
      simp [hw]
    have neg : h y < 0 := by
      rw [e]
      exact Finset.sum_neg (fun i hi => not_not.mp (hn hi)) hIn
    obtain ⟨a, ha, rfl⟩ := hy
    have : 0 ≤ h (∑ i, a i • w i) := by
      simp only [map_sum, map_smul, hw, smul_eq_mul, mul_one]
      exact Finset.sum_nonneg fun i _ => ha i
    linarith

end Arche.Lessons.LatticePolytopes.HalfOpen
