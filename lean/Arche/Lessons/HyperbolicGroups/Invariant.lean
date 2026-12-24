import Arche.Lessons.HyperbolicGroups.QuasiGeodesics
import Arche.Lessons.HyperbolicGroups.Thin
import Arche.Lessons.Geometric.Generators
import Arche.Lessons.Geometric.FiniteIndex
import Arche.Lessons.Geometric.MilnorSchwarz

namespace Arche.Lessons.HyperbolicGroups.Invariant

open Arche.Lessons.HyperbolicGroups Arche.Lessons.HyperbolicGroups.Chains
  Arche.Lessons.HyperbolicGroups.Thin Arche.Lessons.HyperbolicGroups.QuasiGeodesics

/-- The two inequalities of part (a) with the constant `C`. -/
def Rough {X Y : Type*} [MetricSpace X] [MetricSpace Y] (C : ℝ) (f : X → Y) : Prop :=
  ∀ x x', 1 / C * dist x x' - C ≤ dist (f x) (f x') ∧ dist (f x) (f x') ≤ C * dist x x' + C

section Spaces
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Points `t 0 = 0, …, t n = L` of `T` that are nearly the integers. -/
lemma sample {T : Set ℝ} {L : ℝ} (h : Parameters T L) : ∃ (n : ℕ) (t : ℕ → ℝ),
    (∀ i ≤ n, t i ∈ T) ∧ t 0 = 0 ∧ t n = L ∧
    (∀ i ≤ n, ∀ j ≤ n, |(|t i - t j| - |(i : ℝ) - j|)| ≤ 1) ∧
    ∀ s ∈ T, ∃ i ≤ n, |s - t i| ≤ 1 := by
  have L0 : 0 ≤ L := (h.sub h.last).1
  let n := ⌈L⌉₊
  have nL : L ≤ n := Nat.le_ceil L
  have Ln : (n : ℝ) < L + 1 := Nat.ceil_lt_add_one L0
  have pick (i : ℕ) : ∃ t : ℝ, (i ≤ n → t ∈ T ∧ (i : ℝ) - 1 ≤ t ∧ t ≤ i) ∧
      (i = 0 → t = 0) ∧ (i = n → t = L) := by
    by_cases e : i = n
    · subst e
      refine ⟨L, fun _ => ⟨h.last, by linarith, nL⟩, fun z => ?_, fun _ => rfl⟩
      rw [z] at nL
      exact le_antisymm (by simpa using nL) L0
    · rcases i with _ | i
      · exact ⟨0, fun _ => ⟨h.zero, by simp, by simp⟩, fun _ => rfl, fun k => absurd k e⟩
      · by_cases lt : i + 1 < n
        · have : ((i + 1 : ℕ) : ℝ) < L := Nat.lt_ceil.mp lt
          push_cast at this
          obtain ⟨t, ht, a, b⟩ := h.meets i (Nat.cast_nonneg i) this.le
          exact ⟨t, fun _ => ⟨ht, by push_cast; linarith, by push_cast; exact b⟩,
            fun k => absurd k (Nat.succ_ne_zero i), fun k => absurd k e⟩
        · exact ⟨0, fun k => absurd (lt_of_le_of_ne k e) lt,
            fun k => absurd k (Nat.succ_ne_zero i), fun k => absurd k e⟩
  choose t a b c using pick
  refine ⟨n, t, fun i hi => (a i hi).1, b 0 rfl, c n rfl, ?_, ?_⟩
  · have ordered (i j : ℕ) (hj : j ≤ n) (lt : i < j) :
        |(|t i - t j| - |(i : ℝ) - j|)| ≤ 1 := by
      obtain ⟨_, i1, i2⟩ := a i (by omega)
      obtain ⟨_, j1, j2⟩ := a j hj
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
      rw [abs_sub_comm (t i), abs_sub_comm (i : ℝ), abs_of_nonneg (by linarith : 0 ≤ t j - t i),
        abs_of_nonneg (by linarith : 0 ≤ (j : ℝ) - i), abs_le]
      constructor <;> linarith
    intro i hi j hj
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact ordered i j hj lt
    · simp
    · rw [abs_sub_comm (t i), abs_sub_comm (i : ℝ)]
      exact ordered j i hi lt
  · intro s hs
    obtain ⟨s0, sL⟩ := h.sub hs
    have le : ⌈s⌉₊ ≤ n := Nat.ceil_mono sL
    obtain ⟨_, i1, i2⟩ := a _ le
    refine ⟨_, le, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith [Nat.le_ceil s, Nat.ceil_lt_add_one s0]

/-- Step 1. -/
lemma pull {C δ : ℝ} (geoX : HasGeodesics X) (geoY : HasGeodesics Y) (hC : 1 ≤ C) {f : X → Y}
    (hf : Rough C f) (hY : Hyp Y δ) : ∃ ε, Hyp X ε := by
  have C0 : 0 < C := by linarith
  obtain ⟨R, R0, morse⟩ := QuasiGeodesics.certificate δ C (2 * C) hC (by linarith)
  -- the image of a side runs near a side in `Y`
  have side {x y : X} {T : Set ℝ} {γ : ℝ → X} (g : Geodesic T γ x y) {S : Set ℝ} {σ : ℝ → Y}
      (k : Geodesic S σ (f x) (f y)) :
      (∀ t ∈ T, ∃ t' ∈ T, dist (γ t) (γ t') ≤ 1 ∧ ∃ s ∈ S, dist (f (γ t')) (σ s) ≤ R) ∧
      ∀ s ∈ S, ∃ t ∈ T, dist (σ s) (f (γ t)) ≤ R := by
    obtain ⟨n, t, mem, t0, tn, close, near⟩ := sample g.par
    have quasi : QuasiGeodesic C (2 * C) n (fun i => f (γ (t i))) := by
      intro i hi j hj
      obtain ⟨lo, up⟩ := hf (γ (t i)) (γ (t j))
      rw [g.iso _ (mem i hi) _ (mem j hj)] at lo up
      obtain ⟨a, b⟩ := abs_le.mp (close i hi j hj)
      have inv : 1 / C ≤ 1 := (div_le_one C0).mpr hC
      have inv0 : 0 < 1 / C := by positivity
      constructor
      · have := mul_le_mul_of_nonneg_left
          (show |(i : ℝ) - j| - 1 ≤ |t i - t j| by linarith) inv0.le
        rw [mul_sub, mul_one] at this
        linarith
      · have := mul_le_mul_of_nonneg_left
          (show |t i - t j| ≤ |(i : ℝ) - j| + 1 by linarith) C0.le
        linarith
    obtain ⟨m1, m2⟩ := morse hY n _ quasi S σ (by simpa [t0, tn, g.start, g.finish] using k)
    constructor
    · intro r hr
      obtain ⟨i, hi, h⟩ := near r hr
      obtain ⟨s, hs, h'⟩ := m2 i hi
      exact ⟨t i, mem i hi, by rwa [g.iso _ hr _ (mem i hi)], s, hs, h'⟩
    · intro s hs
      obtain ⟨i, hi, h⟩ := m1 s hs
      exact ⟨t i, mem i hi, h⟩
  let η := C * (2 * R + (4 * δ + 1) + C) + 1
  have η0 : 0 ≤ η := by have := hY.1; positivity
  have one {x y z : X} {a b c : Set X} (ha : Side x y a) (hb : Side y z b) (hc : Side z x c) :
      Near η a b c := by
    obtain ⟨A, α, ga, rfl⟩ := ha
    obtain ⟨B, β, gb, rfl⟩ := hb
    obtain ⟨D, γ, gc, rfl⟩ := hc
    obtain ⟨A', α', ka⟩ := geoY (f x) (f y)
    obtain ⟨B', β', kb⟩ := geoY (f y) (f z)
    obtain ⟨D', γ', kc⟩ := geoY (f z) (f x)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', d1, s, hs, d2⟩ := (side ga ka).1 t ht
    have back {q : X} {r : Y} (h1 : dist (α' s) r ≤ 4 * δ + 1) (h2 : dist r (f q) ≤ R) :
        dist (α t) q ≤ η := by
      have im : dist (f (α t')) (f q) ≤ 2 * R + (4 * δ + 1) := by
        linarith [dist_triangle4 (f (α t')) (α' s) r (f q)]
      have lo := (hf (α t') q).1
      rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ C0] at lo
      have : dist (α t') q ≤ C * (2 * R + (4 * δ + 1) + C) := by nlinarith
      linarith [dist_triangle (α t) (α t') q]
    obtain ⟨_, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, h⟩ := (thin_of_hyp hY _ _ _ _ _ _
      ⟨A', α', ka, rfl⟩ ⟨B', β', kb, rfl⟩ ⟨D', γ', kc, rfl⟩).1 _ ⟨s, hs, rfl⟩
    · obtain ⟨v, hv, h'⟩ := (side gb kb).2 u hu
      exact ⟨_, Or.inl ⟨v, hv, rfl⟩, back h h'⟩
    · obtain ⟨v, hv, h'⟩ := (side gc kc).2 u hu
      exact ⟨_, Or.inr ⟨v, hv, rfl⟩, back h h'⟩
  exact ⟨_, hyp_of_thin geoX
    (fun x y z a b c ha hb hc => ⟨one ha hb hc, one hb hc ha, one hc ha hb⟩) η0⟩
end Spaces

section Groups
variable {G I J : Type} [Group G]

/-- Step 2: the generating family does not matter. -/
lemma independent [Finite I] [Finite J] (S : Group.Generators G I) (T : Group.Generators G J)
    (h : ∃ δ, Hyp (WordSpace S) δ) : ∃ δ, Hyp (WordSpace T) δ := by
  obtain ⟨δ, h⟩ := h
  obtain ⟨C, hC, comp, _⟩ := Geometric.Generators.comparison S T
  have C1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have C0 : (0 : ℝ) < C := by linarith
  refine pull (hasGeodesics T) (hasGeodesics S) C1 (f := fun g : G => g) (fun g k => ?_) h
  obtain ⟨a, b⟩ := comp g k
  have a' : dist (α := WordSpace S) g k ≤ C * dist (α := WordSpace T) g k :=
    (Nat.cast_le (α := ℝ).mpr a).trans_eq (Nat.cast_mul _ _)
  have b' : dist (α := WordSpace T) g k ≤ C * dist (α := WordSpace S) g k :=
    (Nat.cast_le (α := ℝ).mpr b).trans_eq (Nat.cast_mul _ _)
  constructor
  · rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ C0]
    nlinarith
  · linarith

lemma hypGroup_iff [Finite I] (S : Group.Generators G I) :
    HypGroup G ↔ ∃ δ, Hyp (WordSpace S) δ :=
  ⟨fun ⟨_, T, h⟩ => independent T S h, fun ⟨_, h⟩ => .of S h⟩

/-- A finitely generated group has a finite generating family. -/
lemma family (h : Group.FG G) : ∃ (I : Type) (_ : Finite I), Nonempty (Group.Generators G I) := by
  obtain ⟨S, gen, fin⟩ := Group.fg_iff.mp h
  exact ⟨S, fin.to_subtype, ⟨Group.Generators.ofSet gen⟩⟩

/-- Step 2: subgroups of finite index. -/
lemma finite_index [Group.FG G] (H : Subgroup G) [H.FiniteIndex] :
    HypGroup H ↔ HypGroup G := by
  obtain ⟨I, _, ⟨S⟩⟩ := family (G := G) inferInstance
  obtain ⟨fg, incl⟩ := Geometric.FiniteIndex.inclusion S H
  obtain ⟨J, _, ⟨T⟩⟩ := family fg
  obtain ⟨C, hC, qi, dense⟩ := incl T
  have C0 : 0 < C := by linarith
  rw [hypGroup_iff S, hypGroup_iff T]
  constructor
  · rintro ⟨δ, h⟩
    choose r hr using dense
    have hr' (g : G) : dist (α := WordSpace S) g (r g : G) ≤ C := hr g
    have up (g k : H) : dist (α := WordSpace S) (g : G) (k : G) ≤
      C * dist (α := WordSpace T) g k + C := (qi g k).2
    have lo (g k : H) : dist (α := WordSpace T) g k / C - C ≤
      dist (α := WordSpace S) (g : G) (k : G) := (qi g k).1
    refine pull (hasGeodesics S) (hasGeodesics T) (C := 3 * C ^ 2) (by nlinarith)
      (f := fun g : G => r g) (fun g k => ?_) h
    have t1 := dist_triangle4 (α := WordSpace S) g (r g : G) (r k : G) k
    have t2 := dist_triangle4 (α := WordSpace S) (r g : G) g k (r k : G)
    have a := hr' g
    have b := hr' k
    have a' := (dist_comm (α := WordSpace S) (r g : G) g).trans_le a
    have b' := (dist_comm (α := WordSpace S) (r k : G) k).trans_le b
    have u := up (r g) (r k)
    have l := lo (r g) (r k)
    rw [sub_le_iff_le_add, div_le_iff₀ C0] at l
    have d0 : 0 ≤ dist (α := WordSpace T) (r g) (r k) := dist_nonneg
    have e0 : 0 ≤ dist (α := WordSpace S) g k := dist_nonneg
    constructor
    · rw [one_div, inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg d0 (by nlinarith : 0 ≤ 3 * C ^ 2 - C), sq_nonneg (C - 1),
        (by nlinarith : 1 ≤ C ^ 2), mul_le_mul hC hC zero_le_one C0.le]
    · nlinarith [mul_nonneg e0 (by nlinarith : 0 ≤ 3 * C ^ 2 - C)]
  · rintro ⟨δ, h⟩
    refine pull (hasGeodesics T) (hasGeodesics S) hC (f := fun g : H => (g : G))
      (fun g k => ?_) h
    have := qi g k
    rw [one_div, inv_mul_eq_div]
    exact this

/-- Step 2: an action on a hyperbolic space. -/
lemma action {X : Type} [MetricSpace X] [MulAction G X] (hX : ∃ δ, Hyp X δ)
    (geo : ∀ x y : X, ∃ γ, Geodesic (Set.Icc 0 (dist x y)) γ x y ∨
      ∃ L : ℕ, dist x y = L ∧ Geodesic (steps L) γ x y)
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) (R : ℝ) (hR : 0 ≤ R)
    (dense : ∀ x : X, ∃ g : G, dist x (g • o) ≤ R)
    (proper : ∀ r : ℝ, {g : G | dist o (g • o) ≤ r}.Finite) : HypGroup G := by
  obtain ⟨δ, hX⟩ := hX
  have geo' : HasGeodesics X := fun x y => by
    obtain ⟨γ, h | ⟨L, _, h⟩⟩ := geo x y <;> exact ⟨_, _, h⟩
  have chains : Geometric.MilnorSchwarz.Chains (X := X) := by
    intro x y
    obtain ⟨T, γ, g, int⟩ : ∃ T γ, Geodesic T γ x y ∧ ∀ k : ℕ, (k : ℝ) < dist x y → (k : ℝ) ∈ T := by
      obtain ⟨γ, h | ⟨L, e, h⟩⟩ := geo x y
      · exact ⟨_, γ, h, fun k hk => ⟨Nat.cast_nonneg k, hk.le⟩⟩
      · exact ⟨_, γ, h, fun k hk => ⟨k, by rw [e] at hk; exact_mod_cast hk.le, rfl⟩⟩
    let t (k : ℕ) : ℝ := if (k : ℝ) < dist x y then k else dist x y
    have mem (k : ℕ) : t k ∈ T := by
      unfold t; split_ifs with h
      · exact int k h
      · exact g.par.last
    refine ⟨⌈dist x y⌉₊, fun k => γ (t k), ?_, ?_, ?_, (Nat.ceil_lt_add_one dist_nonneg).le⟩
    · have : t 0 = 0 := by
        unfold t; split_ifs with h
        · simp
        · exact le_antisymm (by simpa using h) dist_nonneg
      simp only [this, g.start]
    · have : t ⌈dist x y⌉₊ = dist x y := ite_eq_right (not_lt.mpr (Nat.le_ceil _))
      simp only [this, g.finish]
    · intro k hk
      have lt : (k : ℝ) < dist x y := Nat.lt_ceil.mp hk
      rw [g.iso _ (mem k) _ (mem (k + 1)), abs_le]
      unfold t
      rw [ite_eq_left lt]
      push_cast
      split_ifs <;> constructor <;> linarith
  obtain ⟨fg, qi⟩ := Geometric.MilnorSchwarz.orbitQI o iso chains R hR dense proper
  obtain ⟨J, _, ⟨T⟩⟩ := family fg
  obtain ⟨C, hC, h, _⟩ := qi T
  refine (hypGroup_iff T).mpr (pull (hasGeodesics T) geo' hC (f := fun g : G => g • o)
    (fun g k => ?_) hX)
  rw [one_div, inv_mul_eq_div]
  exact h g k
end Groups

/-- `grp.hyperbolic.invariant.proof` -/
theorem certificate :
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y], HasGeodesics X → HasGeodesics Y →
      ∀ (C : ℝ) (f : X → Y), 1 ≤ C →
        (∀ x x', 1 / C * dist x x' - C ≤ dist (f x) (f x') ∧
          dist (f x) (f x') ≤ C * dist x x' + C) →
        (∃ δ, Hyp Y δ) → ∃ δ, Hyp X δ) ∧
    (∀ (G : Type) [Group G],
      (∀ (I J : Type) [Finite I] [Finite J] (S : Group.Generators G I)
        (T : Group.Generators G J),
        (∃ δ, Hyp (WordSpace S) δ) ↔ ∃ δ, Hyp (WordSpace T) δ) ∧
      (Group.FG G → ∀ (H : Subgroup G) [H.FiniteIndex], HypGroup H ↔ HypGroup G)) ∧
    ∀ (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X], (∃ δ, Hyp X δ) →
      (∀ x y : X, ∃ γ, Geodesic (Set.Icc 0 (dist x y)) γ x y ∨
        ∃ L : ℕ, dist x y = L ∧ Geodesic (steps L) γ x y) →
      (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) →
      ∀ (o : X) (R : ℝ), 0 ≤ R → (∀ x : X, ∃ g : G, dist x (g • o) ≤ R) →
        (∀ r : ℝ, {g : G | dist o (g • o) ≤ r}.Finite) → HypGroup G :=
  ⟨fun _ _ _ _ gX gY _ _ hC hf ⟨_, h⟩ => pull gX gY hC hf h,
    fun _ _ => ⟨fun _ _ _ _ S T => ⟨independent S T, independent T S⟩,
      fun _ H _ => finite_index H⟩,
    fun _ _ _ _ _ hX geo iso o R hR => action hX geo iso o R hR⟩

end Arche.Lessons.HyperbolicGroups.Invariant
