import Arche.Developments.OrbitsApart.Claim6
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Items.OrbitsApart

/-!
Certificates for the drills of
`library/drills/dev.top.built.orbit-space.when-orbits-stay-apart.yaml`.

`OrbitSpaces.Orbits G X` is the set of the orbits of the group `G` on `X` with the quotient topology:
a set of orbits is open if the points in these orbits form an open set of `X`. `OrbitSpaces.q G` sends
each point to its orbit.
-/

open Arche.Lessons.First.W4Topology
open Arche.Lessons.First.W4Topology.OrbitSpaces
open Arche.Developments.OrbitsApart.Claim2
open Arche.Developments.OrbitsApart.Claim3
open Arche.Developments.OrbitsApart.Claim4
open Arche.Developments.OrbitsApart.Claim5
open Arche.Developments.OrbitsApart.Claim6

/-! ### Count the orbits -/

/-- The line divided by the numbers `c ≠ 0` under multiplication. -/
abbrev T : Type := Orbits ℝˣ ℝ

theorem T_iff (x y : ℝ) : q ℝˣ x = q ℝˣ y ↔ ∃ c : ℝ, c ≠ 0 ∧ y = c * x := by
  rw [q_eq_iff]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, g.ne_zero, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, h⟩

theorem T_zero (x : ℝ) : q ℝˣ x = q ℝˣ 0 ↔ x = 0 := by
  rw [T_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    exact (mul_eq_zero.1 h.symm).resolve_left hc
  · rintro rfl
    exact ⟨1, one_ne_zero, by simp⟩

theorem T_one (x : ℝ) : q ℝˣ x = q ℝˣ 1 ↔ x ≠ 0 := by
  rw [T_iff]
  constructor
  · rintro ⟨c, hc, h⟩ rfl
    simp at h
  · exact fun h => ⟨x⁻¹, inv_ne_zero h, (inv_mul_cancel₀ h).symm⟩

theorem T_ne : q ℝˣ (0 : ℝ) ≠ q ℝˣ 1 := fun h => (T_one 0).1 h rfl

theorem T_two (t : T) : t = q ℝˣ 0 ∨ t = q ℝˣ 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, q ℝˣ x = t := Quotient.exists_rep t
  rw [T_zero, T_one]
  exact em _

theorem T_open (U : Set T) : IsOpen U ↔ U = ∅ ∨ U = {q ℝˣ 1} ∨ U = univ := by
  constructor
  · intro hU
    by_cases h0 : q ℝˣ 0 ∈ U
    · obtain ⟨x, hx, hne⟩ := (dense_compl_singleton (0 : ℝ)).inter_open_nonempty _
        ((OrbitSpaces.isOpen_iff ℝˣ U).1 hU) ⟨0, h0⟩
      have h1 : q ℝˣ 1 ∈ U := (T_one x).2 hne ▸ hx
      exact .inr (.inr (eq_univ_of_forall fun t => by rcases T_two t with rfl | rfl <;> assumption))
    · by_cases h1 : q ℝˣ 1 ∈ U
      · refine .inr (.inl (ext fun t => ?_))
        rcases T_two t with rfl | rfl
        · exact iff_of_false h0 T_ne
        · exact iff_of_true h1 rfl
      · exact .inl (eq_empty_of_forall_notMem fun t => by
          rcases T_two t with rfl | rfl <;> assumption)
  · rintro (rfl | rfl | rfl)
    · exact isOpen_empty
    · rw [OrbitSpaces.isOpen_iff, show q ℝˣ ⁻¹' {q ℝˣ (1 : ℝ)} = {0}ᶜ from ext T_one]
      exact isOpen_compl_singleton
    · exact isOpen_univ

/-- The drill `scaled-lines`. The numbers are 3, 5, 2 and 3. -/
theorem scaled_lines :
    -- multiplication by positive numbers: `S` is the space of orbits
    (∀ x y : ℝ, Signs.q x = Signs.q y ↔ ∃ g : ℝ, 0 < g ∧ g * y = x) ∧
    (∀ U : Set Signs.S, IsOpen U ↔ IsOpen {x : ℝ | Signs.q x ∈ U}) ∧
    Nat.card Signs.S = 3 ∧ {U : Set Signs.S | IsOpen U}.ncard = 5 ∧
    -- the three classes and the open sets of the explanation
    Signs.q ⁻¹' {Signs.m} = Iio 0 ∧ Signs.q ⁻¹' {Signs.o} = {0} ∧ Signs.q ⁻¹' {Signs.p} = Ioi 0 ∧
    (∀ U : Set Signs.S, IsOpen U ↔
      U = ∅ ∨ U = {Signs.m} ∨ U = {Signs.p} ∨ U = {Signs.m, Signs.p} ∨ U = univ) ∧
    -- multiplication by numbers different from 0
    (∀ x y : ℝ, q ℝˣ x = q ℝˣ y ↔ ∃ c : ℝ, c ≠ 0 ∧ y = c * x) ∧
    (∀ U : Set T, IsOpen U ↔ IsOpen {x : ℝ | q ℝˣ x ∈ U}) ∧
    Nat.card T = 2 ∧ {U : Set T | IsOpen U}.ncard = 3 ∧
    -- the numbers different from 0 form one class; the open sets of the explanation
    q ℝˣ ⁻¹' {q ℝˣ (1 : ℝ)} = {x | x ≠ 0} ∧
    ∀ U : Set T, IsOpen U ↔ U = ∅ ∨ U = {q ℝˣ 1} ∨ U = univ := by
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, -⟩ := Signs.signs
  refine ⟨s1, fun _ => Iff.rfl, ?_, ?_, s6, s7, s8, s9, T_iff, fun _ => Iff.rfl, ?_, ?_,
    ext T_one, T_open⟩
  · rw [← ncard_univ, show (univ : Set Signs.S) = {Signs.m, Signs.o, Signs.p} from
      (eq_univ_of_forall s2).symm]
    exact ncard_eq_three.2 ⟨_, _, _, s3, s5, s4.symm, rfl⟩
  · have e : {U : Set Signs.S | IsOpen U} =
        {∅, {Signs.m}, {Signs.p}, {Signs.m, Signs.p}, univ} := ext s9
    have hm : ∀ {A B : Set Signs.S} (x : Signs.S), x ∈ B → x ∉ A → A ≠ B :=
      fun x hB hA h => hA (h ▸ hB)
    have n1 := s3.symm
    have n2 := s4.symm
    have n3 := s5.symm
    rw [e, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
    · exact hm Signs.o trivial (by simp [n1, n2])
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hm Signs.m (by simp) (by simp [s5]), hm Signs.o trivial (by simp [n2])⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hm Signs.p rfl (by simp [n3]), hm Signs.p (by simp) (by simp [n3]),
        hm Signs.o trivial (by simp [n1])⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hm Signs.m rfl (by simp), hm Signs.p rfl (by simp), hm Signs.m (by simp) (by simp),
        hm Signs.o trivial (by simp)⟩
  · rw [← ncard_univ, show (univ : Set T) = {q ℝˣ 0, q ℝˣ 1} from (eq_univ_of_forall T_two).symm]
    exact ncard_pair T_ne
  · have e : {U : Set T | IsOpen U} = {∅, {q ℝˣ 1}, univ} := ext T_open
    rw [e]
    refine ncard_eq_three.2 ⟨_, _, _, (singleton_nonempty _).ne_empty.symm, empty_ne_univ, fun h => ?_, rfl⟩
    exact T_ne (h ▸ mem_univ (q ℝˣ 0) : q ℝˣ 0 ∈ ({q ℝˣ 1} : Set T))

/-! ### Without an order -/

/-- The five functions of the drill `functions-of-pairs`. -/
def fns : Fin 5 → ℝ → ℝ → ℝ :=
  ![fun x y => x ^ 2 + y ^ 2, fun x y => x - y, fun x y => |x - y|, fun x y => max x y,
    fun x y => x ^ 2 * y]

/-- The drill `functions-of-pairs`: the first, the third and the fourth function do not change when
`x` and `y` are exchanged, and the other two do. The same three are the functions that depend only on
the orbit `{x, y}`. -/
theorem functions_of_pairs :
    (∀ i, (∀ x y, fns i x y = fns i y x) ↔ i ∈ ({0, 2, 3} : Set (Fin 5))) ∧
    (∀ i, (∃ k : Pairs → ℝ, ∀ x y, fns i x y = k (pair x y)) ↔ i ∈ ({0, 2, 3} : Set (Fin 5))) ∧
    -- the notes: the pairs that refute the second and the last
    fns 1 1 0 ≠ fns 1 0 1 ∧ fns 4 1 2 = 2 ∧ fns 4 2 1 = 4 ∧
    -- `x - y` changes its sign
    ∀ x y, fns 1 y x = -fns 1 x y := by
  have key : ∀ i, (∀ x y, fns i x y = fns i y x) ↔ i ∈ ({0, 2, 3} : Set (Fin 5)) := by
    intro i
    fin_cases i
    · exact iff_of_true (fun x y => add_comm _ _) (by simp)
    · exact iff_of_false (fun h => by have := h 1 0; norm_num [fns] at this) (by simp)
    · exact iff_of_true (fun x y => abs_sub_comm x y) (by simp)
    · exact iff_of_true (fun x y => max_comm x y) (by simp)
    · exact iff_of_false (fun h => by have := h 1 2; norm_num [fns] at this) (by simp)
  refine ⟨key, fun i => (Iff.trans ⟨?_, fun h => ?_⟩ (key i)), by norm_num [fns], by norm_num [fns],
    by norm_num [fns], fun x y => (neg_sub x y).symm⟩
  · rintro ⟨k, hk⟩ x y
    rw [hk, hk, pair, pair, (pair_iff (x, y) (y, x)).2 (.inr rfl)]
  · refine ⟨Quotient.lift (fun p : ℝ × ℝ => fns i p.1 p.2) fun p r hpr => ?_, fun x y => rfl⟩
    rcases (pair_iff p r).1 (Quotient.sound hpr) with rfl | rfl
    · rfl
    · exact h _ _

/-- The drill `from-sum-and-product`. The numbers are 1, 17 and 9. -/
theorem from_sum_and_product :
    -- sum 4 and product 3: the smaller number is 1, and there are such numbers
    (∀ x y : ℝ, x + y = 4 → x * y = 3 → min x y = 1) ∧ (∃ x y : ℝ, x + y = 4 ∧ x * y = 3) ∧
    (∀ t : ℝ, t ^ 2 - 4 * t + 3 = (t - 1) * (t - 3)) ∧
    -- sum 3 and product -4
    (∀ x y : ℝ, x + y = 3 → x * y = -4 → x ^ 2 + y ^ 2 = 17) ∧
    (∃ x y : ℝ, x + y = 3 ∧ x * y = -4) ∧
    -- the largest product of two numbers with the sum 6
    IsGreatest {p : ℝ | ∃ x y : ℝ, x + y = 6 ∧ x * y = p} 9 ∧
    -- the reasons
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = (x + y) ^ 2 - 2 * (x * y)) ∧
    ∀ s p : ℝ, (∃ x y : ℝ, x + y = s ∧ x * y = p) ↔ 4 * p ≤ s ^ 2 := by
  refine ⟨fun x y h1 h2 => ?_, ⟨1, 3, by norm_num, by norm_num⟩, fun t => by ring,
    fun x y h1 h2 => by linear_combination (x + y + 3) * h1 - 2 * h2,
    ⟨4, -1, by norm_num, by norm_num⟩, ⟨⟨3, 3, by norm_num, by norm_num⟩, ?_⟩, fun x y => by ring,
    Arche.Developments.OrbitsApart.Claim3.certificate.2.2.2.2.1⟩
  · have : (x - 1) * (x - 3) = 0 := by linear_combination x * h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · rw [show x = 1 by linarith, show y = 3 by linarith]
      norm_num
    · rw [show x = 3 by linarith, show y = 1 by linarith]
      norm_num
  · rintro p ⟨x, y, h, rfl⟩
    have := region x y
    rw [h] at this
    linarith

/-! ### Can they be kept apart? -/

/-- Any two different classes lie in open sets of classes that have no common element. -/
def Apart (S : Type) [TopologicalSpace S] : Prop :=
  ∀ a b : S, a ≠ b → ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ∩ V = ∅

theorem apart_iff (S : Type) [TopologicalSpace S] : Apart S ↔ T2Space S := by
  simp only [Apart, ← disjoint_iff_inter_eq_empty]
  exact ⟨fun h => ⟨fun a b hab => h a b hab⟩, fun h a b hab => h.t2 hab⟩

/-- The map `x ↦ -x` of the line. -/
def flip : Equiv.Perm ℝ := Equiv.neg ℝ

theorem flip_flip (x : ℝ) : flip (flip x) = x := neg_neg x

/-- Two points of the plane have the same orbit under the turns exactly if they have the same
distance from the origin. -/
theorem turns_iff (z w : ℂ) : q Circle z = q Circle w ↔ ‖z‖ = ‖w‖ := by
  rw [q_eq_iff]
  constructor
  · rintro ⟨g, h : w = g • z⟩
    rw [h, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  · intro h
    by_cases hz : z = 0
    · have hw : w = 0 := by rwa [hz, norm_zero, eq_comm, norm_eq_zero] at h
      exact ⟨1, by simp [hz, hw]⟩
    · have hn : ‖w / z‖ = 1 := by
        rw [norm_div, h, div_self]
        rw [← h]
        exact norm_ne_zero_iff.2 hz
      refine ⟨⟨w / z, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
      change w = w / z * z
      rw [div_mul_cancel₀ _ hz]

/-- The plane divided by the numbers `c ≠ 0`, which move `(x, y)` to `(cx, cy)`. -/
abbrev Lines : Type := Orbits ℝˣ (ℝ × ℝ)

theorem lines_iff (p r : ℝ × ℝ) :
    q ℝˣ p = q ℝˣ r ↔ ∃ c : ℝ, c ≠ 0 ∧ r = (c * p.1, c * p.2) := by
  rw [q_eq_iff]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨g, g.ne_zero, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Units.mk0 c hc, h⟩

/-- An open set that contains the class of the origin contains all classes. -/
theorem lines_open {U : Set Lines} (hU : IsOpen U) (h0 : q ℝˣ ((0, 0) : ℝ × ℝ) ∈ U) : U = univ := by
  refine eq_univ_of_forall fun t => ?_
  obtain ⟨p, rfl⟩ : ∃ p, q ℝˣ p = t := Quotient.exists_rep t
  have hc : Continuous fun c : ℝ => (c * p.1, c * p.2) := by fun_prop
  have ho := ((OrbitSpaces.isOpen_iff ℝˣ U).1 hU).preimage hc
  obtain ⟨c, hcU, hne⟩ := (dense_compl_singleton (0 : ℝ)).inter_open_nonempty _ ho
    ⟨0, by simpa using h0⟩
  rw [(lines_iff p _).2 ⟨c, hne, rfl⟩]
  exact hcU

/-- The line divided by the shifts by whole numbers is a circle. -/
theorem circle : ∃ e : Orbits (Shifts ints) ℝ ≃ₜ Circle,
    ∀ x : ℝ, (e (q (Shifts ints) x) : ℂ) = Complex.exp (2 * Real.pi * x * Complex.I) := by
  have hq : IsQuotientMap fun x : ℝ =>
      AddCircle.homeomorphCircle one_ne_zero (x : AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle one_ne_zero).isQuotientMap.comp isQuotientMap_quotient_mk'
  obtain ⟨e, he⟩ := exists_homeomorph (Shifts ints) hq fun x y => by
    rw [(AddCircle.homeomorphCircle one_ne_zero).injective.eq_iff, shifts_iff, eq_comm,
      ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, h⟩
      exact ⟨n, by rw [h]; simp⟩
    · rintro ⟨n, h⟩
      exact ⟨n, ⟨n, rfl⟩, by rw [zsmul_one] at h; linarith⟩
  refine ⟨e, fun x => ?_⟩
  rw [he, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The drill `which-stay-apart`: in the first, the third and the fourth case any two different
classes can be kept apart, and in the second and the last they cannot. -/
theorem which_stay_apart :
    -- the classes of the five cases
    ((∀ x y : ℝ, q (Shifts ints) x = q (Shifts ints) y ↔ ∃ n : ℤ, y = x + n) ∧
      (∀ x y : ℝ, q (Shifts rats) x = q (Shifts rats) y ↔ ∃ r : ℚ, y = x + r) ∧
      (∀ x y : ℝ, q (Two flip) x = q (Two flip) y ↔ y = x ∨ y = -x) ∧
      (∀ z w : ℂ, q Circle z = q Circle w ↔ ∃ g : ℂ, ‖g‖ = 1 ∧ w = g * z) ∧
      ∀ p r : ℝ × ℝ, q ℝˣ p = q ℝˣ r ↔ ∃ c : ℝ, c ≠ 0 ∧ r = (c * p.1, c * p.2)) ∧
    -- the key
    Apart (Orbits (Shifts ints) ℝ) ∧ ¬ Apart (Orbits (Shifts rats) ℝ) ∧
    Apart (Orbits (Two flip) ℝ) ∧ Apart (Orbits Circle ℂ) ∧ ¬ Apart Lines ∧
    -- the explanation: the first space is a circle
    (∃ e : Orbits (Shifts ints) ℝ ≃ₜ Circle,
      ∀ x : ℝ, (e (q (Shifts ints) x) : ℂ) = Complex.exp (2 * Real.pi * x * Complex.I)) ∧
    -- in the second, an open set that is not empty contains all classes
    (∀ V : Set (Orbits (Shifts rats) ℝ), IsOpen V → V.Nonempty → V = univ) ∧
    -- the third group is finite
    Finite (Two flip) ∧
    -- in the fourth the classes are the circles around the origin and the origin itself
    (∀ z w : ℂ, q Circle z = q Circle w ↔ ‖z‖ = ‖w‖) ∧
    -- in the last, an open set that contains the class of the origin contains all others
    ∀ U : Set Lines, IsOpen U → q ℝˣ ((0, 0) : ℝ × ℝ) ∈ U → U = univ := by
  have hr := only_two rats dense_ratGroup
  simp only [apart_iff]
  refine ⟨⟨fun x y => ?_, fun x y => ?_, two_iff flip_flip, fun z w => ?_, lines_iff⟩,
    hausdorff_of_isClosed _ (shifts_continuous _) (E_ints ▸ isClosed_ints),
    fun _ => not_isClosed_rats (E_rats ▸ isClosed_of_hausdorff _), ?_, ?_, fun h => ?_, circle,
    fun V hV hne => ((hr V).1 hV).resolve_left hne.ne_empty, two_finite flip_flip, turns_iff,
    fun U => lines_open⟩
  · rw [q_eq_iff, E_ints]
    rfl
  · rw [q_eq_iff, E_rats]
    rfl
  · rw [q_eq_iff]
    constructor
    · rintro ⟨g, h⟩
      exact ⟨g, g.norm_coe, h⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨⟨g, mem_sphere_zero_iff_norm.2 hg⟩, h⟩
  · have := two_finite flip_flip
    exact (orbit_space (Two flip) (two_continuous flip_flip continuous_neg)).2.2 this inferInstance
  · refine hausdorff_of_isClosed Circle (fun g => continuous_const_smul g) ?_
    have : E Circle ℂ = {p | ‖p.1‖ = ‖p.2‖} := ext fun p => by
      exact (q_eq_iff Circle p.1 p.2).symm.trans (turns_iff p.1 p.2)
    rw [this]
    exact isClosed_eq continuous_fst.norm continuous_snd.norm
  · have hne : q ℝˣ ((0, 0) : ℝ × ℝ) ≠ q ℝˣ (1, 0) := by
      rw [Ne, lines_iff]
      rintro ⟨c, -, h⟩
      simp at h
    obtain ⟨U, V, hU, -, h0, h1, hd⟩ := h.t2 hne
    exact disjoint_left.1 hd (lines_open hU h0 ▸ mem_univ _) h1

/-! ### What cannot change -/

/-- The drill `forced-values`. The numbers are 5, 3 and 7. In each case the function is constant, and
there is such a function. -/
theorem forced_values :
    (∀ f : ℝ → ℝ, Continuous f → (∀ (r : ℚ) (x : ℝ), f (x + r) = f x) → f 0 = 5 →
      f Real.pi = 5 ∧ ∀ x, f x = 5) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ x, f (x + 1) = f x) → (∀ x, f (x + √2) = f x) → f 0 = 3 →
      f (1 / 2) = 3 ∧ ∀ x, f x = 3) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ x, f (2 * x) = f x) → f 1 = 7 →
      f (-5) = 7 ∧ ∀ x, f x = f 0) ∧
    -- there are such functions
    (∃ f : ℝ → ℝ, Continuous f ∧ (∀ (r : ℚ) (x : ℝ), f (x + r) = f x) ∧ f 0 = 5) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f (x + 1) = f x) ∧ (∀ x, f (x + √2) = f x) ∧ f 0 = 3) ∧
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, f (2 * x) = f x) ∧ f 1 = 7 := by
  refine ⟨fun f hf h h0 => ?_, fun f hf h1 h2 h0 => ?_, fun f hf h h1 => ?_,
    ⟨fun _ => 5, continuous_const, fun _ _ => rfl, rfl⟩,
    ⟨fun _ => 3, continuous_const, fun _ => rfl, fun _ => rfl, rfl⟩,
    ⟨fun _ => 7, continuous_const, fun _ => rfl, rfl⟩⟩
  · have : ∀ x, f x = 5 := fun x => (constant rats dense_ratGroup hf
      (by rintro _ ⟨r, rfl⟩ x; exact h r x) x).trans h0
    exact ⟨this _, this⟩
  · have : ∀ x, f x = 3 := fun x => (constant steps dense_steps hf (repeats h1 h2) x).trans h0
    exact ⟨this _, this⟩
  · have hn : ∀ (x : ℝ) (n : ℕ), f (x * (1 / 2) ^ n) = f x := by
      intro x n
      induction n with
      | zero => simp
      | succ n ih => rw [← ih, ← h (x * (1 / 2) ^ (n + 1))]; congr 1; ring
    have h0 : ∀ x, f x = f 0 := by
      intro x
      have hl : Filter.Tendsto (fun n : ℕ => x * (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul x
      have := (hf.tendsto 0).comp hl
      simp only [Function.comp_def, hn] at this
      exact tendsto_nhds_unique tendsto_const_nhds this
    exact ⟨(h0 _).trans ((h0 1).symm.trans h1), h0⟩

end Arche.Drills.Items.OrbitsApart
