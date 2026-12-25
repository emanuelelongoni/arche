import Arche.Lessons.Physics.Units
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.KeysOnAString

open Module Arche.Lessons.Physics.Units

/-!
Certificates for the drills of
`library/drills/dev.phys.observers.one-constant.keys-on-a-string.yaml`.

The definitions are those of `phys.observers.units`: a dimension is a list of exponents for the base
units metre, second, kilogram; `rescale a l x` are the numbers of the quantities `x` with the
dimensions `a` after the change of units `l`; `IsLaw a d f` says that `f` is a law independent of
units by which positive quantities with the dimensions `a` determine a positive quantity of the
dimension `d`; `power x c` is `x₁^c₁ ⋯ x_n^c_n`.
-/

/-- Drill `dev.phys.observers.one-constant.keys-on-a-string/other-threads`. Let `T` be any law
independent of units that gives a time from a length, a mass and `g`. If the time is `2` for the
length `100`, some mass `m` and some `g`, then it is `1` for the length `25`, `3` for `225`, `2` for
four times the mass, and `4` for a quarter of `g`. Every such law is `C √(l / g)`; the mass has no
influence; a quarter of the length gives half the time, `9/4` of it `3/2` of the time, a quarter of
`g` twice the time. For all `m` and `g` there is a law with the time `2` for the length `100`. -/
theorem other_threads :
    (∀ T : (Fin 3 → ℝ) → ℝ, IsLaw pendulum ![0, 1, 0] T →
      (∀ m g : ℝ, 0 < m → 0 < g → T ![100, m, g] = 2 →
        T ![25, m, g] = 1 ∧ T ![225, m, g] = 3 ∧ T ![100, 4 * m, g] = 2 ∧
          T ![100, m, g / 4] = 4) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ l m g : ℝ, 0 < l → 0 < m → 0 < g → T ![l, m, g] = C * √(l / g)) ∧
      ∀ l m m' g : ℝ, 0 < l → 0 < m → 0 < m' → 0 < g →
        T ![l, m', g] = T ![l, m, g] ∧ T ![1 / 4 * l, m, g] = 1 / 2 * T ![l, m, g] ∧
        T ![9 / 4 * l, m, g] = 3 / 2 * T ![l, m, g] ∧ T ![l, m, g / 4] = 2 * T ![l, m, g]) ∧
    ∀ m g : ℝ, 0 < m → 0 < g → ∃ T, IsLaw pendulum ![0, 1, 0] T ∧ T ![100, m, g] = 2 := by
  have root (c x : ℝ) (hc : 0 ≤ c) : √(c ^ 2 * x) = c * √x := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
  refine ⟨fun T hT => ?_, fun m g hm hg => ?_⟩
  · obtain ⟨C, ⟨hC, h⟩, -⟩ := ((one_constant pendulum pendulum_independent _).1 T hT).2 _
      pendulum_time
    have h' (l m g : ℝ) (hl : 0 < l) (hm : 0 < m) (hg : 0 < g) : T ![l, m, g] = C * √(l / g) := by
      rw [h _ (by intro i; fin_cases i <;> simpa), pendulum_power hl hg]
    have key (l m m' g : ℝ) (hl : 0 < l) (hm : 0 < m) (hm' : 0 < m') (hg : 0 < g) :
        T ![l, m', g] = T ![l, m, g] ∧ T ![1 / 4 * l, m, g] = 1 / 2 * T ![l, m, g] ∧
        T ![9 / 4 * l, m, g] = 3 / 2 * T ![l, m, g] ∧ T ![l, m, g / 4] = 2 * T ![l, m, g] := by
      rw [h' _ _ _ hl hm' hg, h' _ _ _ hl hm hg, h' _ _ _ (by positivity) hm hg,
        h' _ _ _ (by positivity) hm hg, h' _ _ _ hl hm (by positivity),
        show 1 / 4 * l / g = (1 / 2) ^ 2 * (l / g) by ring,
        show 9 / 4 * l / g = (3 / 2) ^ 2 * (l / g) by ring,
        show l / (g / 4) = 2 ^ 2 * (l / g) by field_simp; norm_num,
        root _ _ (by norm_num), root _ _ (by norm_num), root _ _ (by norm_num)]
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring
    refine ⟨fun m g hm hg h2 => ?_, ⟨C, hC, h'⟩, key⟩
    obtain ⟨k1, k2, k3, k4⟩ := key 100 m (4 * m) g (by norm_num) hm (by positivity) hg
    rw [h2] at k1 k2 k3 k4
    norm_num at k1 k2 k3 k4
    exact ⟨k2, k3, k1, k4⟩
  · have hq : 0 < √(100 / g) := Real.sqrt_pos.2 (by positivity)
    refine ⟨fun p => 2 / √(100 / g) * power p ![1 / 2, 0, -1 / 2],
      (one_constant pendulum pendulum_independent _).2.2 _ pendulum_time _ (by positivity), ?_⟩
    simp only [pendulum_power (show (0 : ℝ) < 100 by norm_num) hg]
    field_simp

/-- A formula `v = F(h, d, g)` for the speed is right in all units: whenever it holds for the
positive numbers `v`, `h`, `d`, `g` of a fall in one system of units, it holds for the numbers of the
same fall in units of length and time that are `l` and `m` times smaller. -/
def RightInAllUnits (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ v h d g l m : ℝ, 0 < v → 0 < h → 0 < d → 0 < g → 0 < l → 0 < m →
    v = F h d g → l * m⁻¹ * v = F (l * h) (l * d) (l * (m ^ 2)⁻¹ * g)

/-- For each fall for which the formula `v = F(h, d, g)` is right there are other units in which it is
wrong for the same fall; and there is a fall for which it is right. -/
def AlwaysWrongInSomeUnits (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∃ v h d g : ℝ, 0 < v ∧ 0 < h ∧ 0 < d ∧ 0 < g ∧ v = F h d g) ∧
  ∀ v h d g : ℝ, 0 < v → 0 < h → 0 < d → 0 < g → v = F h d g →
    ∃ l m : ℝ, 0 < l ∧ 0 < m ∧ l * m⁻¹ * v ≠ F (l * h) (l * d) (l * (m ^ 2)⁻¹ * g)

lemma AlwaysWrongInSomeUnits.not_right {F : ℝ → ℝ → ℝ → ℝ} (hF : AlwaysWrongInSomeUnits F) :
    ¬RightInAllUnits F := by
  obtain ⟨⟨v, h, d, g, hv, hh, hd, hg, e⟩, H⟩ := hF
  obtain ⟨l, m, hl, hm, hne⟩ := H v h d g hv hh hd hg e
  exact fun hR => hne (hR v h d g l m hv hh hd hg hl hm e)

/-- Drill `dev.phys.observers.one-constant.keys-on-a-string/which-can-be-laws`. The formulas
`v = √(2gh)` and `v = √(gh) (1 + h/d)` are right in all units if they are right in one. The formulas
`v = gh`, `v = 4.4 √h` and `v = √(gh + h)` are not; even more, for each fall for which one of them is
right there are units in which it is wrong. The first two right sides are multiplied by `l m⁻¹`,
`h/d` does not change, `gh` is multiplied by `l² m⁻²`. For `g = 9.8` the root of `2g` is `4.4` up to
`0.03`. -/
theorem which_can_be_laws :
    (RightInAllUnits (fun h _ g => √(2 * g * h)) ∧
      RightInAllUnits (fun h d g => √(g * h) * (1 + h / d)) ∧
      ¬RightInAllUnits (fun h _ g => g * h) ∧
      ¬RightInAllUnits (fun h _ _ => 4.4 * √h) ∧
      ¬RightInAllUnits (fun h _ g => √(g * h + h))) ∧
    (AlwaysWrongInSomeUnits (fun h _ g => g * h) ∧
      AlwaysWrongInSomeUnits (fun h _ _ => 4.4 * √h) ∧
      AlwaysWrongInSomeUnits (fun h _ g => √(g * h + h))) ∧
    (∀ h d g l m : ℝ, 0 < h → 0 < d → 0 < g → 0 < l → 0 < m →
      √(2 * (l * (m ^ 2)⁻¹ * g) * (l * h)) = l * m⁻¹ * √(2 * g * h) ∧
      √((l * (m ^ 2)⁻¹ * g) * (l * h)) * (1 + l * h / (l * d)) =
        l * m⁻¹ * (√(g * h) * (1 + h / d)) ∧
      l * h / (l * d) = h / d ∧
      (l * (m ^ 2)⁻¹ * g) * (l * h) = l ^ 2 * (m ^ 2)⁻¹ * (g * h)) ∧
    |√(2 * 9.8) - 4.4| < 0.03 := by
  have root (c x : ℝ) (hc : 0 ≤ c) : √(c ^ 2 * x) = c * √x := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
  have fac : ∀ h d g l m : ℝ, 0 < h → 0 < d → 0 < g → 0 < l → 0 < m →
      √(2 * (l * (m ^ 2)⁻¹ * g) * (l * h)) = l * m⁻¹ * √(2 * g * h) ∧
      √((l * (m ^ 2)⁻¹ * g) * (l * h)) * (1 + l * h / (l * d)) =
        l * m⁻¹ * (√(g * h) * (1 + h / d)) ∧
      l * h / (l * d) = h / d ∧
      (l * (m ^ 2)⁻¹ * g) * (l * h) = l ^ 2 * (m ^ 2)⁻¹ * (g * h) := by
    intro h d g l m hh hd hg hl hm
    have e : l * h / (l * d) = h / d := mul_div_mul_left _ _ hl.ne'
    refine ⟨?_, ?_, e, by ring⟩
    · rw [← root _ _ (by positivity)]; congr 1; ring
    · rw [e, show l * (m ^ 2)⁻¹ * g * (l * h) = (l * m⁻¹) ^ 2 * (g * h) by ring,
        root _ _ (by positivity), mul_assoc]
  have w2 : AlwaysWrongInSomeUnits (fun h _ g => g * h) := by
    refine ⟨⟨1, 1, 1, 1, by norm_num⟩, fun v h d g hv _ _ _ e => ⟨2, 1, by norm_num, by norm_num, ?_⟩⟩
    intro h2
    norm_num at h2 e
    nlinarith
  have w3 : AlwaysWrongInSomeUnits (fun h _ _ => 4.4 * √h) := by
    refine ⟨⟨4.4, 1, 1, 1, by norm_num⟩,
      fun v h d g hv _ _ _ e => ⟨2 ^ 2, 1, by norm_num, by norm_num, ?_⟩⟩
    intro h2
    simp only [root _ _ (show (0 : ℝ) ≤ 2 by norm_num)] at h2 e
    norm_num at h2 e
    linarith
  have w4 : AlwaysWrongInSomeUnits (fun h _ g => √(g * h + h)) := by
    refine ⟨⟨√(1 * 1 + 1), 1, 1, 1, by positivity, by norm_num, by norm_num, by norm_num, rfl⟩,
      fun v h d g hv hh _ hg e => ⟨2, 2, by norm_num, by norm_num, ?_⟩⟩
    intro h2
    have h3 : g * h + h = 2 * (2 ^ 2)⁻¹ * g * (2 * h) + 2 * h := by
      refine (Real.sqrt_inj (by positivity) (by positivity)).1 ?_
      refine e.symm.trans (Eq.trans ?_ h2)
      norm_num
    norm_num at h3
    linarith
  refine ⟨⟨?_, ?_, w2.not_right, w3.not_right, w4.not_right⟩, ⟨w2, w3, w4⟩, fac, ?_⟩
  · intro v h d g l m _ hh hd hg hl hm e
    exact ((fac h d g l m hh hd hg hl hm).1.trans (by rw [e])).symm
  · intro v h d g l m _ hh hd hg hl hm e
    exact ((fac h d g l m hh hd hg hl hm).2.1.trans (by rw [e])).symm
  · have h1 : (4.4 : ℝ) < √(2 * 9.8) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : √(2 * 9.8) < (4.43 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [abs_lt]; constructor <;> linarith

/-- Dimensions of a time `T`, a length `l` and `g`. -/
def list1 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![1, -2, 0]]

/-- Dimensions of a time `T`, two lengths `l` and `d`, a mass `m` and `g`. -/
def list2 : Fin 5 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![1, 0, 0], ![0, 0, 1], ![1, -2, 0]]

/-- Dimensions of a time `T`, a length `l` and a mass `m`. -/
def list3 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]

/-- Dimensions of a speed `v`, a length `r`, `g` and two densities. -/
def list4 : Fin 5 → Fin 3 → ℝ :=
  ![![1, -1, 0], ![1, 0, 0], ![1, -2, 0], ![-3, 0, 1], ![-3, 0, 1]]

/-- The product `x^c` is a pure number: no change of units changes it, whatever positive values the
quantities have. -/
def IsPure {n : ℕ} (a : Fin n → Fin 3 → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ x l, Positive x → Positive l → power (rescale a l x) c = power x c

/-- `x^c` is a pure number exactly if the combination of the rows with the coefficients `c` is `0`. -/
lemma isPure_iff {n : ℕ} (a : Fin n → Fin 3 → ℝ) (c : Fin n → ℝ) :
    IsPure a c ↔ c ∈ relations a := by
  have e (x l) (hx : Positive x) (hl : Positive l) :
      power (rescale a l x) c = power l (∑ i, c i • a i) * power x c := by
    rw [← power_power a c hl, ← power_mul (fun i => power_pos hl _) hx]; rfl
  constructor
  · intro h
    change ∑ i, c i • a i = 0
    have h1 := h (fun _ => 1) (fun j => Real.exp ((∑ i, c i • a i) j)) (fun _ => one_pos)
      (positive_exp _)
    rw [e _ _ (fun _ => one_pos) (positive_exp _), power_exp] at h1
    have h2 : power (fun _ : Fin n => (1 : ℝ)) c = 1 := by simp [power]
    rw [h2, mul_one, Real.exp_eq_one_iff] at h1
    exact dotProduct_self_eq_zero.1 h1
  · intro (h : ∑ i, c i • a i = 0) x l hx hl
    rw [e x l hx hl, h]
    simp [power]

/-- If the rows span everything, there are `n - 3` independent pure numbers. -/
lemma count_of_top {n : ℕ} {a : Fin n → Fin 3 → ℝ}
    (h : ∀ j, Pi.single j 1 ∈ Submodule.span ℝ (Set.range a)) :
    finrank ℝ (Submodule.span ℝ (Set.range a)) = 3 ∧ finrank ℝ (relations a) + 3 = n := by
  have ht : Submodule.span ℝ (Set.range a) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  have h1 : finrank ℝ (Submodule.span ℝ (Set.range a)) = 3 := by rw [ht]; simp
  have := finrank_relations a
  exact ⟨h1, by omega⟩

/-- Drill `dev.phys.observers.one-constant.keys-on-a-string/count-pure-numbers`. For each list the
exponents of the products that are pure numbers are the elements of the space `relations`, whose
dimension is the number of independent ones: `1`, `2`, `0`, `2`. The numbers of independent rows are
`2`, `3`, `3`, `3`. In the third list only the product with all exponents `0` is pure. The examples
of the explanation are pure numbers and, where there are two, independent: `T √(g/l)`; `T √(g/l)` and
`d/l`; `v / √(gr)` and the ratio of the densities. -/
theorem count_pure_numbers :
    (finrank ℝ (relations list1) = 1 ∧ finrank ℝ (relations list2) = 2 ∧
      finrank ℝ (relations list3) = 0 ∧ finrank ℝ (relations list4) = 2) ∧
    (∀ (n : ℕ) (a : Fin n → Fin 3 → ℝ) (c : Fin n → ℝ), IsPure a c ↔ c ∈ relations a) ∧
    (finrank ℝ (Submodule.span ℝ (Set.range list1)) = 2 ∧
      finrank ℝ (Submodule.span ℝ (Set.range list2)) = 3 ∧
      finrank ℝ (Submodule.span ℝ (Set.range list3)) = 3 ∧
      finrank ℝ (Submodule.span ℝ (Set.range list4)) = 3) ∧
    (∀ c, IsPure list3 c ↔ c = 0) ∧
    (IsPure list1 ![1, -1 / 2, 1 / 2] ∧
      ∀ T l g : ℝ, 0 < l → 0 < g → power ![T, l, g] ![1, -1 / 2, 1 / 2] = T * √(g / l)) ∧
    (IsPure list2 ![1, -1 / 2, 0, 0, 1 / 2] ∧ IsPure list2 ![0, -1, 1, 0, 0] ∧
      LinearIndependent ℝ ![![1, -1 / 2, 0, 0, 1 / 2], (![0, -1, 1, 0, 0] : Fin 5 → ℝ)] ∧
      ∀ T l d m g : ℝ, 0 < l → 0 < g →
        power ![T, l, d, m, g] ![1, -1 / 2, 0, 0, 1 / 2] = T * √(g / l) ∧
        power ![T, l, d, m, g] ![0, -1, 1, 0, 0] = d / l) ∧
    (IsPure list4 ![1, -1 / 2, -1 / 2, 0, 0] ∧ IsPure list4 ![0, 0, 0, 1, -1] ∧
      LinearIndependent ℝ ![![1, -1 / 2, -1 / 2, 0, 0], (![0, 0, 0, 1, -1] : Fin 5 → ℝ)] ∧
      ∀ v r g ρ ρ' : ℝ, 0 < r → 0 < g →
        power ![v, r, g, ρ, ρ'] ![1, -1 / 2, -1 / 2, 0, 0] = v / √(g * r) ∧
        power ![v, r, g, ρ, ρ'] ![0, 0, 0, 1, -1] = ρ / ρ') := by
  have pure {n : ℕ} {a : Fin n → Fin 3 → ℝ} {c : Fin n → ℝ} (h : ∑ i, c i • a i = 0) :
      IsPure a c := (isPure_iff a c).2 h
  have p1 : IsPure list1 ![1, -1 / 2, 1 / 2] := pure (by
    ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, list1])
  have r1 : finrank ℝ (relations list1) = 1 := by
    have h : relations list1 = Submodule.span ℝ {![1, -1 / 2, 1 / 2]} := by
      ext c
      rw [Submodule.mem_span_singleton]
      constructor
      · intro (hc : ∑ i, c i • list1 i = 0)
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp [Fin.sum_univ_succ, list1] at h0 h1
        refine ⟨c 0, ?_⟩
        ext j
        fin_cases j <;> simp <;> linarith
      · rintro ⟨t, rfl⟩
        exact Submodule.smul_mem _ t ((isPure_iff _ _).1 p1)
    rw [h]
    exact finrank_span_singleton fun h0 => by simpa using congrFun h0 0
  have s1 : finrank ℝ (Submodule.span ℝ (Set.range list1)) = 2 := by
    have := finrank_relations list1
    omega
  have mem {n : ℕ} (a : Fin n → Fin 3 → ℝ) (i : Fin n) :
      a i ∈ Submodule.span ℝ (Set.range a) := Submodule.subset_span ⟨i, rfl⟩
  have c2 := count_of_top (a := list2) (by
    intro j
    fin_cases j
    · convert mem list2 1 using 1; ext j; fin_cases j <;> simp [list2]
    · convert mem list2 0 using 1; ext j; fin_cases j <;> simp [list2]
    · convert mem list2 3 using 1; ext j; fin_cases j <;> simp [list2])
  have c3 := count_of_top (a := list3) (by
    intro j
    fin_cases j
    · convert mem list3 1 using 1; ext j; fin_cases j <;> simp [list3]
    · convert mem list3 0 using 1; ext j; fin_cases j <;> simp [list3]
    · convert mem list3 2 using 1; ext j; fin_cases j <;> simp [list3])
  have c4 := count_of_top (a := list4) (by
    intro j
    fin_cases j
    · convert mem list4 1 using 1; ext j; fin_cases j <;> simp [list4]
    · convert Submodule.sub_mem _ (mem list4 1) (mem list4 0) using 1
      ext j; fin_cases j <;> simp [list4]
    · convert Submodule.add_mem _ (mem list4 3) (Submodule.smul_mem _ (3 : ℝ) (mem list4 1)) using 1
      ext j; fin_cases j <;> simp [list4])
  have zero3 : finrank ℝ (relations list3) = 0 := by omega
  have invroot {x : ℝ} (hx : 0 < x) : x ^ (-1 / 2 : ℝ) = (√x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]; norm_num
  have root {x : ℝ} : x ^ (2⁻¹ : ℝ) = √x := by rw [Real.sqrt_eq_rpow]; norm_num
  refine ⟨⟨r1, by omega, zero3, by omega⟩, fun n a c => isPure_iff a c, ⟨s1, c2.1, c3.1, c4.1⟩,
    fun c => ?_, ⟨p1, fun T l g hl hg => ?_⟩, ⟨pure ?_, pure ?_, ?_, fun T l d m g hl hg => ⟨?_, ?_⟩⟩,
    ⟨pure ?_, pure ?_, ?_, fun v r g ρ ρ' hr hg => ⟨?_, ?_⟩⟩⟩
  · rw [isPure_iff, Submodule.finrank_eq_zero.1 zero3, Submodule.mem_bot]
  · rw [Real.sqrt_div hg.le]
    simp only [power, Fin.prod_univ_succ]
    simp [invroot hl, root]
    exact Or.inl (by ring)
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, list2]
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, list2]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩
  · rw [Real.sqrt_div hg.le]
    simp only [power, Fin.prod_univ_succ]
    simp [invroot hl, root]
    exact Or.inl (by ring)
  · simp only [power, Fin.prod_univ_succ]
    simp [Real.rpow_neg_one]
    ring
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, list4]
  · ext j; fin_cases j <;> norm_num [Fin.sum_univ_succ, list4]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp at h0 h3
    exact ⟨h0, h3⟩
  · rw [Real.sqrt_mul hg.le]
    simp only [power, Fin.prod_univ_succ]
    simp [invroot hr, invroot hg]
    ring
  · simp only [power, Fin.prod_univ_succ]
    simp [Real.rpow_neg_one]
    ring

end Arche.Drills.Items.KeysOnAString
