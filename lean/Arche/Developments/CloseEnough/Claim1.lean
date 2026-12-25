import Arche.Lessons.First.W4Topology.FiltersSuffice
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.CloseEnough.Claim1

/-!
Certificate for the claim `m1` of `dev.top.filters.filters-suffice.close-enough`, stated in
the opening and in the sections "Which families are allowed?" and "One definition of a limit".

The notions are those of the text, and filters are families of sets:
* `FilterBase 𝓑`: `𝓑` is not empty, no member is empty, and inside `B ∩ B'` lies a member;
* `Laws 𝓕`: `𝓕` is a filter, that is, not empty, closed under larger sets and under `S ∩ T`;
* `Proper 𝓕`: `𝓕` is a filter and `∅` does not belong to it;
* `generatedBy 𝓑`: all sets that contain a member of `𝓑`;
* `image f 𝓕`: all `V` with `f⁻¹(V)` in `𝓕`;
* `reaches 𝓕 y`: `𝓕` converges to `y`, that is, every open set around `y` belongs to `𝓕`;
* `nbhds x`: all sets `N` such that some open set contains `x` and lies in `N`;
* `ContAt _ _ f x`: the inverse image of each neighbourhood of `f x` is a neighbourhood of `x`.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases Arche.Lessons.First.W4Topology.FiltersSuffice
open Arche.Lessons.First.W4Topology.AtAPoint

/-- The one definition: `f` has the limit `y` along `𝓕` if the image of `𝓕` converges to `y`. -/
def HasLimit {X Y : Type*} [TopologicalSpace Y] (f : X → Y) (𝓕 : Set (Set X)) (y : Y) : Prop :=
  reaches (image f 𝓕) y

/-- The sets `{N, N + 1, …}` of natural numbers. -/
def tails : Set (Set ℕ) := {B | ∃ N : ℕ, B = {n | n ≥ N}}

/-- The sets `(r, ∞)` for all real `r`. -/
def rays : Set (Set ℝ) := {B | ∃ r : ℝ, B = Ioi r}

/-- The sets `(1, ∞), (2, ∞), (3, ∞), …`. -/
def natRays : Set (Set ℝ) := {B | ∃ n : ℕ, 1 ≤ n ∧ B = Ioi (n : ℝ)}

/-- The sets `(0, r)` for `r > 0`. -/
def rightOfZero : Set (Set ℝ) := {B | ∃ r : ℝ, r > 0 ∧ B = Ioo 0 r}

/-- The sets `(-r, r)` without the point `0`, for `r > 0`. -/
def aroundZero : Set (Set ℝ) := {B | ∃ r : ℝ, r > 0 ∧ B = Ioo (-r) r \ {0}}

section
variable {X Y I : Type*}

/-- How to see that a family `S i`, for the `i` with `p i`, is a filter base. -/
theorem base_of {p : I → Prop} {S : I → Set X} (h0 : ∃ i, p i) (h1 : ∀ i, p i → (S i).Nonempty)
    (h2 : ∀ i j, p i → p j → ∃ k, p k ∧ S k ⊆ S i ∩ S j) : FilterBase {B | ∃ i, p i ∧ B = S i} := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h0
    exact ⟨S i, i, hi, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact h1 i hi
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨k, hk, hs⟩ := h2 i j hi hj
    exact ⟨S k, ⟨k, hk, rfl⟩, hs⟩

/-- The same for a family `S i` with all `i`. -/
theorem base_of_all [Nonempty I] {S : I → Set X} (h1 : ∀ i, (S i).Nonempty)
    (h2 : ∀ i j, ∃ k, S k ⊆ S i ∩ S j) : FilterBase {B | ∃ i, B = S i} := by
  have h := base_of (p := fun _ : I => True) (S := S) ⟨Classical.arbitrary I, trivial⟩
    (fun i _ => h1 i) fun i j _ _ => (h2 i j).imp fun _ hk => ⟨trivial, hk⟩
  simpa only [true_and] using h

theorem tails_base : FilterBase tails :=
  base_of_all (fun N => ⟨N, le_refl N⟩) fun N M => ⟨max N M, fun _ hn =>
    ⟨le_trans (le_max_left N M) hn, le_trans (le_max_right N M) hn⟩⟩

theorem rays_base : FilterBase rays :=
  base_of_all (fun r => ⟨r + 1, lt_add_one r⟩) fun r s => ⟨max r s, fun _ ht =>
    ⟨lt_of_le_of_lt (le_max_left r s) ht, lt_of_le_of_lt (le_max_right r s) ht⟩⟩

theorem natRays_base : FilterBase natRays := by
  refine base_of ⟨1, le_rfl⟩ (fun n _ => ⟨n + 1, lt_add_one (n : ℝ)⟩) fun n m hn _ =>
    ⟨max n m, hn.trans (le_max_left n m), fun t ht => ?_⟩
  have ht' : ((max n m : ℕ) : ℝ) < t := ht
  rw [Nat.cast_max] at ht'
  exact max_lt_iff.1 ht'

theorem rightOfZero_base : FilterBase rightOfZero := by
  refine base_of ⟨1, one_pos⟩ (fun r hr => nonempty_Ioo.2 hr) fun r s hr hs =>
    ⟨min r s, lt_min hr hs, fun t ht => ?_⟩
  exact ⟨⟨ht.1, ht.2.trans_le (min_le_left r s)⟩, ht.1, ht.2.trans_le (min_le_right r s)⟩

theorem aroundZero_base : FilterBase aroundZero := by
  refine base_of ⟨1, one_pos⟩ (fun r hr => ⟨r / 2, ⟨?_, ?_⟩, ?_⟩) fun r s hr hs =>
    ⟨min r s, lt_min hr hs, fun t ht => ?_⟩
  · linarith
  · linarith
  · exact (half_pos hr).ne'
  · obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    have := min_le_left r s
    have := min_le_right r s
    exact ⟨⟨⟨by linarith, by linarith⟩, h3⟩, ⟨by linarith, by linarith⟩, h3⟩

/-- The limit along a generated filter is the sentence from the beginning. -/
theorem hasLimit_iff [TopologicalSpace Y] (𝓑 : Set (Set X)) (f : X → Y) (y : Y) :
    HasLimit f (generatedBy 𝓑) y ↔ ∀ V, IsOpen V → y ∈ V → ∃ B ∈ 𝓑, f '' B ⊆ V := by
  simp only [image_subset_iff]
  rfl

/-- For a family `S i`, for the `i` with `p i`. -/
theorem hasLimit_family [TopologicalSpace Y] (p : I → Prop) (S : I → Set X) (f : X → Y) (y : Y) :
    HasLimit f (generatedBy {B | ∃ i, p i ∧ B = S i}) y ↔
      ∀ V, IsOpen V → y ∈ V → ∃ i, p i ∧ ∀ t ∈ S i, f t ∈ V := by
  rw [hasLimit_iff]
  refine forall₃_congr fun V _ _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    exact ⟨i, hi, fun t ht => h ⟨t, ht, rfl⟩⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, image_subset_iff.2 h⟩

theorem hasLimit_family_all [TopologicalSpace Y] (S : I → Set X) (f : X → Y) (y : Y) :
    HasLimit f (generatedBy {B | ∃ i, B = S i}) y ↔
      ∀ V, IsOpen V → y ∈ V → ∃ i, ∀ t ∈ S i, f t ∈ V := by
  simpa only [true_and] using hasLimit_family (fun _ => True) S f y

/-- On the real line it is enough to look at the intervals `(y - ε, y + ε)`. -/
theorem open_iff_eps {P : Set ℝ → Prop} (hP : ∀ V W, V ⊆ W → P V → P W) (y : ℝ) :
    (∀ V, IsOpen V → y ∈ V → P V) ↔ ∀ ε > 0, P {z | |z - y| < ε} := by
  constructor
  · intro h ε hε
    refine h _ (isOpen_lt (by fun_prop) continuous_const) ?_
    change |y - y| < ε
    rwa [sub_self, abs_zero]
  · intro h V hV hy
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 hV y hy
    exact hP _ _ (fun z hz => hs hz) (h ε hε)

/-- The open sets around `x` form a filter base, and it generates the neighbourhoods of `x`. -/
theorem open_base [TopologicalSpace X] (x : X) :
    FilterBase {U : Set X | IsOpen U ∧ x ∈ U} ∧
      generatedBy {U : Set X | IsOpen U ∧ x ∈ U} = nbhds x := by
  refine ⟨⟨⟨univ, isOpen_univ, trivial⟩, fun U hU => ⟨x, hU.2⟩, fun U hU V hV =>
    ⟨U ∩ V, ⟨hU.1.inter hV.1, hU.2, hV.2⟩, Subset.rfl⟩⟩, ?_⟩
  ext N
  exact ⟨fun ⟨U, hU, h⟩ => ⟨U, hU.1, hU.2, h⟩, fun ⟨U, hU, hx, h⟩ => ⟨U, ⟨hU, hx⟩, h⟩⟩

theorem laws_image {𝓕 : Set (Set X)} (h : Laws 𝓕) (f : X → Y) : Laws (image f 𝓕) := by
  obtain ⟨A, hA⟩ := h.someSet
  exact ⟨⟨univ, h.enlarge hA (subset_univ A)⟩, fun {A B} hA hAB => h.enlarge hA (preimage_mono hAB),
    fun {A B} hA hB => h.meet hA hB⟩

theorem contAt_iff_hasLimit [TX : TopologicalSpace X] [TY : TopologicalSpace Y] (f : X → Y)
    (x : X) : ContAt TX TY f x ↔ HasLimit f (nbhds x) (f x) := by
  refine ⟨fun h => reaches_image h (proper_nbhds x).1 (reaches_nbhds x), ?_⟩
  rintro h N ⟨V, hV, hy, hVN⟩
  exact (proper_nbhds x).1.enlarge (h V hV hy) (preimage_mono hVN)

/-- The sets `(r, ∞)` generate all sets that contain everything beyond some point. -/
theorem mem_rays (S : Set ℝ) : S ∈ generatedBy rays ↔ ∃ r, ∀ t > r, t ∈ S :=
  ⟨fun ⟨_, ⟨r, hr⟩, h⟩ => ⟨r, fun _ ht => h (hr ▸ ht)⟩, fun ⟨r, h⟩ => ⟨_, ⟨r, rfl⟩, h⟩⟩

theorem rays_eq_natRays : generatedBy rays = generatedBy natRays := by
  refine (generatedBy_subset natRays_base.proper.1 ?_).antisymm
    (generatedBy_subset rays_base.proper.1 ?_)
  · rintro _ ⟨r, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨_, ⟨n + 1, by omega, rfl⟩, Ioi_subset_Ioi ?_⟩
    push_cast
    linarith
  · rintro _ ⟨n, _, rfl⟩
    exact ⟨_, ⟨n, rfl⟩, Subset.rfl⟩

theorem mem_tails (S : Set ℕ) : S ∈ generatedBy tails ↔ Sᶜ.Finite := by
  constructor
  · rintro ⟨_, ⟨N, rfl⟩, h⟩
    refine (finite_lt_nat N).subset fun n hn => ?_
    by_contra hN
    have hN' : N ≤ n := not_lt.1 hN
    exact hn (h hN')
  · intro h
    obtain ⟨N, hN⟩ := h.bddAbove
    refine ⟨_, ⟨N + 1, rfl⟩, fun n hn => ?_⟩
    by_contra hS
    have h1 : n ≤ N := hN hS
    have h2 : N + 1 ≤ n := hn
    omega

/-- What the four families say, with values in any space. -/
theorem limits (Y : Type*) [TopologicalSpace Y] (y : Y) :
    (∀ a : ℕ → Y, HasLimit a (generatedBy tails) y ↔
      ∀ V, IsOpen V → y ∈ V → ∃ N, ∀ n ≥ N, a n ∈ V) ∧
    ∀ f : ℝ → Y,
      (HasLimit f (generatedBy rays) y ↔
        ∀ V, IsOpen V → y ∈ V → ∃ r, ∀ t > r, f t ∈ V) ∧
      (HasLimit f (generatedBy rightOfZero) y ↔
        ∀ V, IsOpen V → y ∈ V → ∃ r > 0, ∀ t, 0 < t → t < r → f t ∈ V) ∧
      (HasLimit f (generatedBy aroundZero) y ↔
        ∀ V, IsOpen V → y ∈ V → ∃ r > 0, ∀ t, t ≠ 0 → |t| < r → f t ∈ V) := by
  have punct (r t : ℝ) : t ∈ Ioo (-r) r \ {0} ↔ t ≠ 0 ∧ |t| < r := by
    rw [abs_lt]
    exact and_comm
  refine ⟨fun a => hasLimit_family_all _ a y, fun f => ⟨hasLimit_family_all _ f y, ?_, ?_⟩⟩
  · refine (hasLimit_family _ _ f y).trans ?_
    simp only [mem_Ioo, and_imp]
  · refine (hasLimit_family _ _ f y).trans ?_
    simp only [punct, and_imp]

end

/-- The claim `m1`. -/
theorem certificate :
    -- the sets that contain a member of a filter base form a proper filter
    (∀ (X : Type*) (𝓑 : Set (Set X)), FilterBase 𝓑 → Proper (generatedBy 𝓑)) ∧
    -- the image of a filter is a filter, and it is proper if the filter is
    (∀ (X Y : Type*) (f : X → Y) (𝓕 : Set (Set X)),
      (Laws 𝓕 → Laws (image f 𝓕)) ∧ (Proper 𝓕 → Proper (image f 𝓕))) ∧
    -- the sets `f(B)` form a filter base, and it generates the image
    (∀ (X Y : Type*) (f : X → Y) (𝓑 : Set (Set X)), FilterBase 𝓑 →
      FilterBase {C | ∃ B ∈ 𝓑, f '' B = C} ∧
      generatedBy {C | ∃ B ∈ 𝓑, f '' B = C} = image f (generatedBy 𝓑)) ∧
    -- the image converges to `y` iff for every open `V` around `y` some `f(B)` lies in `V`
    (∀ (X Y : Type*) [TopologicalSpace Y] (f : X → Y) (𝓑 : Set (Set X)) (y : Y), FilterBase 𝓑 →
      (HasLimit f (generatedBy 𝓑) y ↔ ∀ V, IsOpen V → y ∈ V → ∃ B ∈ 𝓑, f '' B ⊆ V)) ∧
    -- the four families are filter bases
    (FilterBase tails ∧ FilterBase rays ∧ FilterBase rightOfZero ∧ FilterBase aroundZero) ∧
    -- with values in any space, they give the sentences with open sets of the opening
    (∀ (Y : Type*) [TopologicalSpace Y] (y : Y),
      (∀ a : ℕ → Y, HasLimit a (generatedBy tails) y ↔
        ∀ V, IsOpen V → y ∈ V → ∃ N, ∀ n ≥ N, a n ∈ V) ∧
      ∀ f : ℝ → Y,
        (HasLimit f (generatedBy rays) y ↔
          ∀ V, IsOpen V → y ∈ V → ∃ r, ∀ t > r, f t ∈ V) ∧
        (HasLimit f (generatedBy rightOfZero) y ↔
          ∀ V, IsOpen V → y ∈ V → ∃ r > 0, ∀ t, 0 < t → t < r → f t ∈ V) ∧
        (HasLimit f (generatedBy aroundZero) y ↔
          ∀ V, IsOpen V → y ∈ V → ∃ r > 0, ∀ t, t ≠ 0 → |t| < r → f t ∈ V)) ∧
    -- with real values, they give the definitions of calculus with epsilon
    (∀ y : ℝ,
      (∀ a : ℕ → ℝ, HasLimit a (generatedBy tails) y ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - y| < ε) ∧
      ∀ f : ℝ → ℝ,
        (HasLimit f (generatedBy rays) y ↔ ∀ ε > 0, ∃ r, ∀ t > r, |f t - y| < ε) ∧
        (HasLimit f (generatedBy rightOfZero) y ↔
          ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → |f t - y| < ε) ∧
        (HasLimit f (generatedBy aroundZero) y ↔
          ∀ ε > 0, ∃ δ > 0, ∀ t, t ≠ 0 → |t| < δ → |f t - y| < ε)) ∧
    -- all `(r, ∞)` and all `(n, ∞)` generate the same filter: the sets that contain everything
    -- beyond some point
    (FilterBase natRays ∧ generatedBy rays = generatedBy natRays ∧
      ∀ S, S ∈ generatedBy rays ↔ ∃ r, ∀ t > r, t ∈ S) ∧
    -- the sets `{N, N + 1, …}` generate the sets that miss only finitely many numbers
    (∀ S : Set ℕ, S ∈ generatedBy tails ↔ Sᶜ.Finite) ∧
    -- the open sets around `x` generate the filter of the neighbourhoods of `x`
    (∀ (X : Type*) [TopologicalSpace X] (x : X), Proper (nbhds x) ∧
      FilterBase {U : Set X | IsOpen U ∧ x ∈ U} ∧
      generatedBy {U : Set X | IsOpen U ∧ x ∈ U} = nbhds x) ∧
    -- `f` has the limit `f x` along the neighbourhoods of `x` iff `f` is continuous at `x`
    (∀ (X Y : Type*) [TX : TopologicalSpace X] [TY : TopologicalSpace Y] (f : X → Y) (x : X),
      HasLimit f (nbhds x) (f x) ↔ ContAt TX TY f x) ∧
    -- the sets `f(S)` with `S` in a filter need not form a filter
    (∃ (X Y : Type) (f : X → Y) (𝓕 : Set (Set X)), Proper 𝓕 ∧ ¬ Laws {C | ∃ S ∈ 𝓕, f '' S = C}) := by
  refine ⟨fun X 𝓑 h => h.proper, fun X Y f 𝓕 => ⟨fun h => laws_image h f, fun h => proper_image h f⟩,
    fun X Y f 𝓑 h => ⟨h.image f, generatedBy_image 𝓑 f⟩, fun X Y _ f 𝓑 y _ => hasLimit_iff 𝓑 f y,
    ⟨tails_base, rays_base, rightOfZero_base, aroundZero_base⟩, fun Y _ y => limits Y y, fun y => ?_,
    ⟨natRays_base, rays_eq_natRays, mem_rays⟩, mem_tails,
    fun X _ x => ⟨proper_nbhds x, open_base x⟩, fun X Y _ _ f x => (contAt_iff_hasLimit f x).symm,
    ⟨Fin 1, Fin 2, zero, {univ}, wholeProper 0, not_laws_zero⟩⟩
  obtain ⟨h1, h2⟩ := limits ℝ y
  refine ⟨fun a => (h1 a).trans (open_iff_eps ?_ y), fun f => ⟨(h2 f).1.trans (open_iff_eps ?_ y),
    (h2 f).2.1.trans (open_iff_eps ?_ y), (h2 f).2.2.trans (open_iff_eps ?_ y)⟩⟩
  · exact fun V W h ⟨N, hN⟩ => ⟨N, fun n hn => h (hN n hn)⟩
  · exact fun V W h ⟨r, hr⟩ => ⟨r, fun t ht => h (hr t ht)⟩
  · exact fun V W h ⟨r, h0, hr⟩ => ⟨r, h0, fun t ht ht' => h (hr t ht ht')⟩
  · exact fun V W h ⟨r, h0, hr⟩ => ⟨r, h0, fun t ht ht' => h (hr t ht ht')⟩

end Arche.Developments.CloseEnough.Claim1
