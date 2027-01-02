import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Certificates for the claims on the page of `ana.line.supremum`. `IsLUB S s` says that `s` is an
upper bound of `S` and at most every upper bound of `S`; `IsGLB` is the same with the order turned
round. `IsGreatest S m` says that `m` belongs to `S` and is an upper bound of `S`. -/

set_option autoImplicit false

open Filter Topology

namespace Arche.Drills.Claims.LeastUpperBounds

/-- A least upper bound that does not belong to the set: then the set has no largest element. -/
lemma no_greatest {α : Type*} [PartialOrder α] {S : Set α} {s : α} (h : IsLUB S s) (hs : s ∉ S) :
    ¬ ∃ m, IsGreatest S m := by
  rintro ⟨m, hm⟩
  exact hs (hm.isLUB.unique h ▸ hm.1)

lemma isLUB_of_between {S : Set ℝ} {s : ℝ} (h₁ : ∀ x ∈ S, x ≤ s)
    (h₂ : ∀ b < s, ∃ x ∈ S, b < x) : IsLUB S s := by
  refine ⟨h₁, fun b hb => ?_⟩
  by_contra h
  obtain ⟨x, hx, hbx⟩ := h₂ b (not_le.mp h)
  exact absurd (hb hx) (not_le.mpr hbx)

lemma polygon_eq (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / 2 * Real.sin (2 * Real.pi / n) = Real.pi * Real.sinc (2 * Real.pi / n) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have hp := Real.pi_ne_zero
  rw [Real.sinc_of_ne_zero (by positivity)]
  field_simp

lemma polygon_lt (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) / 2 * Real.sin (2 * Real.pi / n) < Real.pi := by
  have h0 : (0 : ℝ) < n := by positivity
  have hp := Real.pi_pos
  calc (n : ℝ) / 2 * Real.sin (2 * Real.pi / n) < (n : ℝ) / 2 * (2 * Real.pi / n) :=
        mul_lt_mul_of_pos_left (Real.sin_lt (by positivity)) (by positivity)
    _ = Real.pi := by field_simp

lemma polygon_lub : IsLUB {a : ℝ | ∃ n : ℕ, 3 ≤ n ∧ a = (n : ℝ) / 2 * Real.sin (2 * Real.pi / n)}
    Real.pi := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact (polygon_lt n hn).le
  · have t : Tendsto (fun n : ℕ => Real.pi * Real.sinc (2 * Real.pi / n)) atTop (𝓝 Real.pi) := by
      have h := (Real.continuous_sinc.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi))
      simpa using h.const_mul Real.pi
    refine le_of_tendsto t (eventually_atTop.mpr ⟨3, fun n hn => ?_⟩)
    rw [← polygon_eq n hn]
    exact hb ⟨n, hn, rfl⟩

lemma rat_between {b : ℝ} (hb : b < √2) : ∃ q : ℚ, b < q ∧ (0 : ℝ) < q ∧ (q : ℝ) ^ 2 < 2 := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (max_lt hb (by positivity : (0 : ℝ) < √2))
  have h0 := (le_max_right _ _).trans_lt h₁
  exact ⟨q, (le_max_left _ _).trans_lt h₁, h0, (Real.lt_sqrt h0.le).mp h₂⟩

lemma le_sqrt {x : ℝ} (h : x ^ 2 < 2) : x ≤ √2 := Real.le_sqrt_of_sq_le h.le

/-- `ana.line.supremum#ceiling`: the first table of the page, line by line. The areas of the
polygons are given by the formula `(n/2)·sin(2π/n)`. The fractions are treated twice: as a set of
real numbers, and in the ordered set `ℚ`. -/
theorem ceiling :
    ((¬ ∃ m, IsGreatest {x : ℝ | x < 2} m) ∧ IsLUB {x : ℝ | x < 2} 2) ∧
    (IsGreatest {x : ℝ | x ≤ 2} 2 ∧ IsLUB {x : ℝ | x ≤ 2} 2) ∧
    ((¬ ∃ m, IsGreatest
        {a : ℝ | ∃ n : ℕ, 3 ≤ n ∧ a = (n : ℝ) / 2 * Real.sin (2 * Real.pi / n)} m) ∧
      IsLUB {a : ℝ | ∃ n : ℕ, 3 ≤ n ∧ a = (n : ℝ) / 2 * Real.sin (2 * Real.pi / n)} Real.pi) ∧
    ((¬ ∃ m, IsGreatest {x : ℝ | 0 < x ∧ x ^ 2 < 2} m) ∧
      IsLUB {x : ℝ | 0 < x ∧ x ^ 2 < 2} √2) ∧
    ((¬ ∃ m, IsGreatest {x : ℝ | (∃ q : ℚ, x = q) ∧ 0 < x ∧ x ^ 2 < 2} m) ∧
      IsLUB {x : ℝ | (∃ q : ℚ, x = q) ∧ 0 < x ∧ x ^ 2 < 2} √2) ∧
    (¬ ∃ s : ℚ, IsLUB {q : ℚ | 0 < q ∧ q ^ 2 < 2} s) ∧
    (¬ ∃ b : ℝ, b ∈ upperBounds {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = n}) ∧
    ((∀ b : ℝ, b ∈ upperBounds (∅ : Set ℝ)) ∧ ¬ ∃ s : ℝ, IsLUB (∅ : Set ℝ) s) := by
  have l2 : IsLUB {x : ℝ | x < 2} 2 := isLUB_Iio
  have g2 : IsGreatest {x : ℝ | x ≤ 2} 2 := ⟨le_refl (2 : ℝ), fun _ h => h⟩
  have lr : IsLUB {x : ℝ | 0 < x ∧ x ^ 2 < 2} √2 := isLUB_of_between (fun x h => le_sqrt h.2)
    fun b hb => by
      obtain ⟨q, h₁, h₂⟩ := rat_between hb
      exact ⟨q, h₂, h₁⟩
  have lq : IsLUB {x : ℝ | (∃ q : ℚ, x = q) ∧ 0 < x ∧ x ^ 2 < 2} √2 :=
    isLUB_of_between (fun x h => le_sqrt h.2.2) fun b hb => by
      obtain ⟨q, h₁, h₂⟩ := rat_between hb
      exact ⟨q, ⟨⟨q, rfl⟩, h₂⟩, h₁⟩
  have s2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨no_greatest l2 (lt_irrefl (2 : ℝ)), l2⟩, ⟨g2, g2.isLUB⟩, ⟨no_greatest polygon_lub ?_,
    polygon_lub⟩, ⟨no_greatest lr fun h => h.2.ne s2, lr⟩,
    ⟨no_greatest lq fun h => h.2.2.ne s2, lq⟩, ?_, ?_, fun b x hx => hx.elim, ?_⟩
  · rintro ⟨n, hn, h⟩
    exact (polygon_lt n hn).ne h.symm
  · rintro ⟨s, hs⟩
    have : IsLUB {x : ℝ | (∃ q : ℚ, x = q) ∧ 0 < x ∧ x ^ 2 < 2} (s : ℝ) := by
      refine isLUB_of_between ?_ fun b hb => ?_
      · rintro _ ⟨⟨q, rfl⟩, h₁, h₂⟩
        exact_mod_cast hs.1 ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
      · obtain ⟨r, hr, hrs⟩ := exists_rat_btwn hb
        have hrs' : r < s := by exact_mod_cast hrs
        obtain ⟨q, ⟨h₁, h₂⟩, hq, -⟩ := hs.exists_between hrs'
        exact ⟨q, ⟨⟨q, rfl⟩, by exact_mod_cast h₁, by exact_mod_cast h₂⟩,
          hr.trans (by exact_mod_cast hq)⟩
    exact irrational_sqrt_two ⟨s, this.unique lq⟩
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    have := hb ⟨n + 1, by omega, rfl⟩
    push_cast at this
    linarith
  · rintro ⟨s, hs⟩
    have := hs.2 (show s - 1 ∈ upperBounds (∅ : Set ℝ) from fun x hx => hx.elim)
    linarith

/-- `ana.line.supremum#move`: `s` is a least upper bound of `S` exactly if, for every `b`, `s ≤ b`
says the same as `x ≤ b` for all `x` in `S`; and then it is the only one. For real numbers, below
the least upper bound there is an element of `S` above any given number. -/
theorem move :
    (∀ {P : Type*} [PartialOrder P] (S : Set P) (s : P),
      (IsLUB S s → ∀ b, s ≤ b ↔ ∀ x ∈ S, x ≤ b) ∧
      ((∀ b, s ≤ b ↔ ∀ x ∈ S, x ≤ b) → IsLUB S s ∧ ∀ t, IsLUB S t → t = s)) ∧
    (∀ (S : Set ℝ) (s b : ℝ), IsLUB S s → b < s → ∃ x ∈ S, b < x) := by
  refine ⟨fun S s => ⟨fun h b => isLUB_le_iff h, fun h => ?_⟩, fun S s b h hb => ?_⟩
  · have l : IsLUB S s := ⟨(h s).mp le_rfl, fun b hb => (h b).mpr hb⟩
    exact ⟨l, fun t ht => ht.unique l⟩
  · obtain ⟨x, hx, h, -⟩ := h.exists_between hb
    exact ⟨x, hx, h⟩

/-- `ana.line.supremum#sum`: a number is an upper bound of all `x + y` exactly if it is at least
`sup S + sup T`, which is therefore the least upper bound of the sums. For empty `T` every number
satisfies the condition. The last part is the example of the cars and the boxes. -/
theorem sum :
    (∀ S T : Set ℝ, S.Nonempty → BddAbove S → T.Nonempty → BddAbove T →
      (∀ b, (∀ x ∈ S, ∀ y ∈ T, x + y ≤ b) ↔ sSup S + sSup T ≤ b) ∧
      IsLUB {z | ∃ x ∈ S, ∃ y ∈ T, z = x + y} (sSup S + sSup T)) ∧
    (∀ (S : Set ℝ) (b : ℝ), ∀ x ∈ S, ∀ y ∈ (∅ : Set ℝ), x + y ≤ b) ∧
    IsLUB {z : ℝ | ∃ x ∈ {x : ℝ | 0 < x ∧ x < 2}, ∃ y ∈ {y : ℝ | 0 < y ∧ y < 1 / 2}, z = x + y}
      (5 / 2) := by
  have key : ∀ (S T : Set ℝ) (s t : ℝ), S.Nonempty → T.Nonempty → IsLUB S s → IsLUB T t →
      (∀ b, (∀ x ∈ S, ∀ y ∈ T, x + y ≤ b) ↔ s + t ≤ b) ∧
      IsLUB {z | ∃ x ∈ S, ∃ y ∈ T, z = x + y} (s + t) := by
    intro S T s t _ _ hs ht
    have h : ∀ b, (∀ x ∈ S, ∀ y ∈ T, x + y ≤ b) ↔ s + t ≤ b := by
      refine fun b => ⟨fun h => ?_, fun h x hx y hy => (add_le_add (hs.1 hx) (ht.1 hy)).trans h⟩
      have h₁ : ∀ y ∈ T, s ≤ b - y := fun y hy => hs.2 fun x hx => by linarith [h x hx y hy]
      have h₂ : t ≤ b - s := ht.2 fun y hy => by linarith [h₁ y hy]
      linarith
    refine ⟨h, ?_, fun b hb => (h b).mp fun x hx y hy => hb ⟨x, hx, y, hy, rfl⟩⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (h _).mpr le_rfl x hx y hy
  refine ⟨fun S T hS bS hT bT => key S T _ _ hS hT (isLUB_csSup hS bS) (isLUB_csSup hT bT),
    fun S b x _ y hy => hy.elim, ?_⟩
  have := (key (Set.Ioo 0 2) (Set.Ioo 0 (1 / 2)) 2 (1 / 2) ⟨1, by norm_num⟩ ⟨1 / 4, by norm_num⟩
    (isLUB_Ioo (by norm_num)) (isLUB_Ioo (by norm_num))).2
  rwa [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at this

/-- `ana.line.supremum#between`: in a partially ordered set the demand for least upper bounds, the
demand that something stands between two sets, and the demand for greatest lower bounds are
equivalent. -/
theorem between (K : Type*) [PartialOrder K] :
    [∀ S : Set K, S.Nonempty → (∃ b, ∀ x ∈ S, x ≤ b) → ∃ s, IsLUB S s,
     ∀ A B : Set K, A.Nonempty → B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a ≤ b) →
      ∃ c, ∀ a ∈ A, ∀ b ∈ B, a ≤ c ∧ c ≤ b,
     ∀ S : Set K, S.Nonempty → (∃ b, ∀ x ∈ S, b ≤ x) → ∃ s, IsGLB S s].TFAE := by
  tfae_have 1 → 2 := by
    rintro h A B hA ⟨b₀, hb₀⟩ hAB
    obtain ⟨c, hc⟩ := h A hA ⟨b₀, fun a ha => hAB a ha b₀ hb₀⟩
    exact ⟨c, fun a ha b hb => ⟨hc.1 ha, hc.2 fun x hx => hAB x hx b hb⟩⟩
  tfae_have 2 → 1 := by
    rintro h S ⟨x₀, hx₀⟩ ⟨b₀, hb₀⟩
    obtain ⟨c, hc⟩ := h S (upperBounds S) ⟨x₀, hx₀⟩ ⟨b₀, hb₀⟩ fun a ha b hb => hb ha
    exact ⟨c, fun x hx => (hc x hx b₀ hb₀).1, fun b hb => (hc x₀ hx₀ b hb).2⟩
  tfae_have 3 → 2 := by
    rintro h A B ⟨a₀, ha₀⟩ hB hAB
    obtain ⟨c, hc⟩ := h B hB ⟨a₀, fun b hb => hAB a₀ ha₀ b hb⟩
    exact ⟨c, fun a ha b hb => ⟨hc.2 fun x hx => hAB a ha x hx, hc.1 hb⟩⟩
  tfae_have 2 → 3 := by
    rintro h S ⟨x₀, hx₀⟩ ⟨b₀, hb₀⟩
    obtain ⟨c, hc⟩ := h (lowerBounds S) S ⟨b₀, hb₀⟩ ⟨x₀, hx₀⟩ fun a ha b hb => ha hb
    exact ⟨c, fun x hx => (hc b₀ hb₀ x hx).2, fun b hb => (hc b hb x₀ hx₀).1⟩
  tfae_finish

/-- `ana.line.supremum#rivals`: a largest element is the least upper bound; without a largest
element the upper bounds are the numbers greater than all elements; for `{2}` there is no smallest
number greater than all elements; and the description with `ε`. -/
theorem rivals :
    (∀ (S : Set ℝ) (m : ℝ), IsGreatest S m → IsLUB S m) ∧
    (∀ S : Set ℝ, (¬ ∃ m, IsGreatest S m) → {b | ∀ x ∈ S, x < b} = upperBounds S) ∧
    (¬ ∃ m, IsLeast {b : ℝ | ∀ x ∈ ({2} : Set ℝ), x < b} m) ∧
    (∀ (S : Set ℝ) (s : ℝ), S.Nonempty →
      (IsLUB S s ↔ (∀ x ∈ S, x ≤ s) ∧ ∀ ε > 0, ∃ x ∈ S, s - ε < x)) := by
  refine ⟨fun S m h => h.isLUB, fun S h => ?_, ?_, fun S s _ => ⟨fun h => ⟨h.1, fun ε hε => ?_⟩,
    fun h => isLUB_of_between h.1 fun b hb => ?_⟩⟩
  · ext b
    refine ⟨fun hb x hx => (hb x hx).le, fun hb x hx => lt_of_le_of_ne (hb hx) ?_⟩
    rintro rfl
    exact h ⟨x, hx, hb⟩
  · rintro ⟨m, hm, hl⟩
    have h2 : (2 : ℝ) < m := hm 2 rfl
    have := hl (show (2 + m) / 2 ∈ {b : ℝ | ∀ x ∈ ({2} : Set ℝ), x < b} by
      rintro x rfl
      linarith)
    linarith
  · obtain ⟨x, hx, h', -⟩ := h.exists_between (show s - ε < s by linarith)
    exact ⟨x, hx, h'⟩
  · obtain ⟨x, hx, h'⟩ := h.2 (s - b) (by linarith)
    exact ⟨x, hx, by linarith⟩

/-- `ana.line.supremum#neighbours`, the last part: a least upper bound of a family in a partially
ordered set is a coproduct of the family in the category with one arrow `x ⟶ y` when `x ≤ y`. -/
lemma coproduct {P J : Type*} [PartialOrder P] (x : J → P) (s : P) :
    IsLUB (Set.range x) s ↔
      ∃ c : CategoryTheory.Limits.Cofan x, c.pt = s ∧
        Nonempty (CategoryTheory.Limits.IsColimit c) := by
  constructor
  · intro h
    refine ⟨CategoryTheory.Limits.Cofan.mk s fun j => CategoryTheory.homOfLE (h.1 ⟨j, rfl⟩), rfl,
      ⟨{ desc := fun t => CategoryTheory.homOfLE (h.2 ?_)
         fac := fun _ _ => Subsingleton.elim _ _
         uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩
    rintro _ ⟨j, rfl⟩
    exact CategoryTheory.leOfHom (t.ι.app ⟨j⟩)
  · rintro ⟨c, rfl, ⟨hc⟩⟩
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact CategoryTheory.leOfHom (c.inj j)
    · exact CategoryTheory.leOfHom (hc.desc
        (CategoryTheory.Limits.Cofan.mk b fun j => CategoryTheory.homOfLE (hb ⟨j, rfl⟩)))

/-- `ana.line.supremum#neighbours`: the mirror, finite sets, the least common multiple of 4 and 6,
unions, the join of two subgroups (also described as the subgroup generated by the union), the
sequence `3, 1, 1, …`, strict bounds, the line without the numbers from 1 up to but not including 2,
and coproducts. -/
theorem neighbours :
    (∀ (S : Set ℝ) (s : ℝ), IsLUB {y | ∃ x ∈ S, y = -x} s ↔ IsGLB S (-s)) ∧
    (∀ S : Set ℝ, S.Finite → S.Nonempty → ∃ m, IsGreatest S m ∧ IsLUB S m) ∧
    (∀ n : ℕ, 0 < n → (4 ∣ n ∧ 6 ∣ n ↔ 12 ∣ n)) ∧
    (∀ {X I : Type*} (A : I → Set X) (B : Set X), (∀ i, A i ⊆ B) ↔ (⋃ i, A i) ⊆ B) ∧
    (∀ {G : Type*} [Group G] (H K : Subgroup G),
      IsLeast {L : Subgroup G | H ≤ L ∧ K ≤ L} (H ⊔ K) ∧
      H ⊔ K = Subgroup.closure ((H : Set G) ∪ K)) ∧
    (∃ (G : Type) (_ : Group G) (H K : Subgroup G),
      ¬ ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K) ∧
    (∀ u : ℕ → ℝ, u 0 = 3 → (∀ n, 1 ≤ n → u n = 1) →
      Tendsto u atTop (𝓝 1) ∧ IsLUB (Set.range u) 3) ∧
    (∀ (S : Set ℝ) (b : ℝ), S.Nonempty → (∀ x ∈ S, x < b) → sSup S ≤ b) ∧
    IsLUB {y : {x : ℝ // x < 1 ∨ 2 ≤ x} | (y : ℝ) < 1} ⟨2, Or.inr le_rfl⟩ ∧
    (∀ {P J : Type*} [PartialOrder P] (x : J → P) (s : P),
      IsLUB (Set.range x) s ↔
        ∃ c : CategoryTheory.Limits.Cofan x, c.pt = s ∧
          Nonempty (CategoryTheory.Limits.IsColimit c)) := by
  refine ⟨fun S s => ?_, fun S hf hn => ?_, fun n _ => by omega, fun A B => Set.iUnion_subset_iff.symm,
    fun H K => ⟨⟨⟨le_sup_left, le_sup_right⟩, fun L h => sup_le h.1 h.2⟩,
      Subgroup.sup_eq_closure H K⟩, ?_, fun u h0 h1 => ⟨?_, ?_, ?_⟩,
    fun S b hS h => csSup_le hS fun x hx => (h x hx).le, ⟨?_, ?_⟩, fun x s => coproduct x s⟩
  · constructor
    · refine fun h => ⟨fun x hx => by linarith [h.1 ⟨x, hx, rfl⟩], fun b hb => ?_⟩
      have := h.2 (show -b ∈ upperBounds {y | ∃ x ∈ S, y = -x} by
        rintro _ ⟨x, hx, rfl⟩
        exact neg_le_neg (hb hx))
      linarith
    · refine fun h => ⟨?_, fun b hb => ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        linarith [h.1 hx]
      · have := h.2 (show -b ∈ lowerBounds S from fun x hx => by linarith [hb ⟨x, hx, rfl⟩])
        linarith
  · obtain ⟨m, hm, h⟩ := hf.exists_maximal hn
    have g : IsGreatest S m := ⟨hm, fun x hx => (le_total x m).elim id fun h' => h hx h'⟩
    exact ⟨m, g, g.isLUB⟩
  · refine ⟨Multiplicative ℤ, inferInstance, Subgroup.zpowers (Multiplicative.ofAdd 2),
      Subgroup.zpowers (Multiplicative.ofAdd 3), ?_⟩
    rintro ⟨L, hL⟩
    have h2 : Multiplicative.ofAdd (2 : ℤ) ∈ (L : Set (Multiplicative ℤ)) :=
      hL ▸ Or.inl (Subgroup.mem_zpowers _)
    have h3 : Multiplicative.ofAdd (3 : ℤ) ∈ (L : Set (Multiplicative ℤ)) :=
      hL ▸ Or.inr (Subgroup.mem_zpowers _)
    have h5 := L.mul_mem h2 h3
    rw [← SetLike.mem_coe, hL] at h5
    rcases h5 with h | h <;> obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h <;>
      have hk := congrArg Multiplicative.toAdd hk <;> simp at hk <;> omega
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => (h1 n hn).symm⟩)
  · rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0.le
    · rw [h1 n hn]
      norm_num
  · exact fun b hb => h0 ▸ hb ⟨0, rfl⟩
  · intro y (hy : (y : ℝ) < 1)
    exact Subtype.coe_le_coe.mp (by simpa using hy.le.trans (by norm_num : (1 : ℝ) ≤ 2))
  · rintro ⟨b, hb | hb⟩ h
    · have := h (show (⟨(b + 1) / 2, Or.inl (by linarith)⟩ : {x : ℝ // x < 1 ∨ 2 ≤ x}) ∈ _ from
        (by linarith : (b + 1) / 2 < 1))
      have : (b + 1) / 2 ≤ b := this
      linarith
    · exact hb

/-- `ana.line.supremum#problems`: (1) if every subset has a least upper bound, then the least upper
bound of the lower bounds of `S` is the greatest lower bound of `S`; for sets of positive divisors
of 60 the bounds in the order of divisibility are written out. (2) What stands between two sets of
real numbers, and when it is only one number. -/
theorem problems :
    (∀ {P : Type*} [PartialOrder P], (∀ T : Set P, ∃ s, IsLUB T s) → ∀ S : Set P,
      (∃ c, IsLUB (lowerBounds S) c) ∧ ∀ c, IsLUB (lowerBounds S) c → IsGLB S c) ∧
    ((∅ : Finset ℕ).lcm id = 1 ∧ ∀ S : Finset ℕ, (∀ x ∈ S, x ∣ 60) →
      (S.lcm id ∣ 60 ∧ (∀ x ∈ S, x ∣ S.lcm id) ∧ ∀ d, (∀ x ∈ S, x ∣ d) → S.lcm id ∣ d) ∧
      ∀ D : Finset ℕ, (∀ d, d ∈ D ↔ d ∣ 60 ∧ ∀ x ∈ S, d ∣ x) →
        D.lcm id ∣ 60 ∧ (∀ x ∈ S, D.lcm id ∣ x) ∧
          ∀ d, d ∣ 60 → (∀ x ∈ S, d ∣ x) → d ∣ D.lcm id) ∧
    (∀ A B : Set ℝ, A.Nonempty → B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a ≤ b) →
      (∀ c, (∀ a ∈ A, ∀ b ∈ B, a ≤ c ∧ c ≤ b) ↔ sSup A ≤ c ∧ c ≤ sInf B) ∧
      ((∃! c, ∀ a ∈ A, ∀ b ∈ B, a ≤ c ∧ c ≤ b) ↔
        ∀ ε > 0, ∃ a ∈ A, ∃ b ∈ B, b - a < ε)) := by
  refine ⟨fun h S => ⟨h _, fun c hc => ⟨fun x hx => hc.2 fun d hd => hd hx, hc.1⟩⟩,
    ⟨Finset.lcm_empty, fun S hS => ⟨⟨Finset.lcm_dvd hS, fun x hx => Finset.dvd_lcm hx,
      fun d hd => Finset.lcm_dvd hd⟩, fun D hD => ⟨Finset.lcm_dvd fun d hd => ((hD d).mp hd).1,
      fun x hx => Finset.lcm_dvd fun d hd => ((hD d).mp hd).2 x hx,
      fun d h₁ h₂ => Finset.dvd_lcm (f := id) ((hD d).mpr ⟨h₁, h₂⟩)⟩⟩⟩, ?_⟩
  rintro A B ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ hAB
  have lA : IsLUB A (sSup A) := isLUB_csSup ⟨a₀, ha₀⟩ ⟨b₀, fun a ha => hAB a ha b₀ hb₀⟩
  have gB : IsGLB B (sInf B) := isGLB_csInf ⟨b₀, hb₀⟩ ⟨a₀, fun b hb => hAB a₀ ha₀ b hb⟩
  have key : ∀ c, (∀ a ∈ A, ∀ b ∈ B, a ≤ c ∧ c ≤ b) ↔ sSup A ≤ c ∧ c ≤ sInf B := fun c =>
    ⟨fun h => ⟨lA.2 fun a ha => (h a ha b₀ hb₀).1, gB.2 fun b hb => (h a₀ ha₀ b hb).2⟩,
      fun h a ha b hb => ⟨(lA.1 ha).trans h.1, h.2.trans (gB.1 hb)⟩⟩
  have le : sSup A ≤ sInf B := lA.2 fun a ha => gB.2 fun b hb => hAB a ha b hb
  refine ⟨key, ?_⟩
  simp only [key]
  constructor
  · intro h ε hε
    have e : sSup A = sInf B := h.unique ⟨le_rfl, le⟩ ⟨le, le_rfl⟩
    obtain ⟨a, ha, h₁, -⟩ := lA.exists_between (show sSup A - ε / 2 < sSup A by linarith)
    obtain ⟨b, hb, -, h₂⟩ := gB.exists_between (show sInf B < sInf B + ε / 2 by linarith)
    exact ⟨a, ha, b, hb, by linarith⟩
  · intro h
    have e : sInf B ≤ sSup A := by
      by_contra hlt
      obtain ⟨a, ha, b, hb, hab⟩ := h (sInf B - sSup A) (by linarith)
      linarith [lA.1 ha, gB.1 hb]
    exact ⟨sSup A, ⟨le_rfl, le⟩, fun c hc => le_antisymm (hc.2.trans e) hc.1⟩

end Arche.Drills.Claims.LeastUpperBounds
