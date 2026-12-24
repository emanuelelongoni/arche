import Arche.Lessons.Varieties.SharedA

/-! The Veronese embedding. The coordinates of the target are indexed by the set `M` of the
exponents of degree `d`. -/

namespace Arche.Lessons.Varieties.Veronese

open MvPolynomial LinearAlgebra.Projectivization
open Arche.Lessons.Varieties.Shared Arche.Lessons.Varieties.SharedA

variable {K σ : Type*} [Field K] {d : ℕ}

/-- The quadratic equations `z_α z_β = z_γ z_δ` for `α + β = γ + δ`. -/
def Eqs (z : Expo σ d → K) : Prop :=
  ∀ α β γ δ : Expo σ d, α.1 + β.1 = γ.1 + δ.1 → z α * z β = z γ * z δ

/-! ### Step 1: exchange single letters -/

/-- The letters in the boxes of `s`. -/
noncomputable def letters (s : Multiset (Expo σ d)) : σ →₀ ℕ := (s.map Subtype.val).sum

/-- By exchanging letters of the first box `α` with letters of the other boxes one can turn it into
any box `β` whose letters are available. The number `N` counts the letters still missing. -/
theorem exchange {z : Expo σ d → K} (hz : Eqs z) (β : Expo σ d) (N : ℕ) :
    ∀ (α : Expo σ d) (s : Multiset (Expo σ d)), (β.1 - α.1).degree = N →
      β.1 ≤ α.1 + letters s → ∃ s', s'.card = s.card ∧ β.1 + letters s' = α.1 + letters s ∧
        z α * (s.map z).prod = z β * (s'.map z).prod := by
  classical
  induction N with
  | zero =>
    intro α s h _
    have hle : β.1 ≤ α.1 := tsub_eq_zero_iff_le.1 ((Finsupp.degree_eq_zero_iff _).1 h)
    obtain ⟨u, hu⟩ := exists_add_of_le hle
    have hu0 : u = 0 := (Finsupp.degree_eq_zero_iff _).1 (by
      have := congrArg Finsupp.degree hu
      rw [map_add, α.2, β.2] at this
      omega)
    have : α = β := Subtype.ext (by rw [hu, hu0, add_zero])
    exact ⟨s, rfl, by rw [this], by rw [this]⟩
  | succ N ih =>
    intro α s h hle
    -- a letter `i` that is missing in `α`
    obtain ⟨i, hi⟩ : ∃ i, α.1 i < β.1 i := by
      by_contra hcon
      push Not at hcon
      rw [tsub_eq_zero_iff_le.2 (show β.1 ≤ α.1 from hcon)] at h
      simp at h
    -- a letter `j` of which `α` has too many
    obtain ⟨j, hj⟩ : ∃ j, β.1 j < α.1 j := by
      by_contra hcon
      push Not at hcon
      obtain ⟨u, hu⟩ := exists_add_of_le (show α.1 ≤ β.1 from hcon)
      have h1 := congrArg Finsupp.degree hu
      rw [map_add, α.2, β.2] at h1
      have hu0 : u = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
      rw [hu, hu0, add_zero] at hi
      exact lt_irrefl _ hi
    have hij : i ≠ j := fun e => by subst e; omega
    -- a box `γ` with the letter `i`
    obtain ⟨γ, hγ, hγi⟩ : ∃ γ ∈ s, γ.1 i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : letters s i = 0 := by
        clear hle
        induction s using Multiset.induction_on with
        | empty => simp [letters]
        | cons γ s ih' =>
          have h2 := ih' fun γ' h => hcon γ' (Multiset.mem_cons_of_mem h)
          rw [letters] at h2 ⊢
          rw [Multiset.map_cons, Multiset.sum_cons, add_apply, h2, hcon γ (Multiset.mem_cons_self _ _)]
      have := hle i
      rw [add_apply, h1] at this
      omega
    obtain ⟨s₀, rfl⟩ := Multiset.exists_cons_of_mem hγ
    obtain ⟨a, ha⟩ := exists_add_of_le (show Finsupp.single j 1 ≤ α.1 from
      Finsupp.single_le_iff.2 (by omega))
    obtain ⟨g, hg⟩ := exists_add_of_le (show Finsupp.single i 1 ≤ γ.1 from
      Finsupp.single_le_iff.2 (by omega))
    have da : 1 + a.degree = d := by rw [← α.2, ha, map_add, Finsupp.degree_single]
    have dg : 1 + g.degree = d := by rw [← γ.2, hg, map_add, Finsupp.degree_single]
    let α' : Expo σ d := ⟨Finsupp.single i 1 + a, by rw [map_add, Finsupp.degree_single, da]⟩
    let γ' : Expo σ d := ⟨Finsupp.single j 1 + g, by rw [map_add, Finsupp.degree_single, dg]⟩
    have hsum : α.1 + γ.1 = α'.1 + γ'.1 := by
      rw [ha, hg]; change _ = Finsupp.single i 1 + a + (Finsupp.single j 1 + g); abel
    have hlet : α.1 + letters (γ ::ₘ s₀) = α'.1 + letters (γ' ::ₘ s₀) := by
      simp only [letters, Multiset.map_cons, Multiset.sum_cons, ← add_assoc, hsum]
    have hdist : (β.1 - α'.1).degree = N := by
      have h1 : β.1 - α.1 = Finsupp.single i 1 + (β.1 - α'.1) := by
        ext k
        have hαk : α.1 k = Finsupp.single j 1 k + a k := by rw [ha]; rfl
        have hαk' : α'.1 k = Finsupp.single i 1 k + a k := rfl
        rw [add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
        rw [Finsupp.single_apply] at hαk hαk' ⊢
        split_ifs at hαk hαk' ⊢ <;> subst_vars
        all_goals omega
      rw [h1, map_add, Finsupp.degree_single] at h
      omega
    obtain ⟨s', hs', hs'', hprod⟩ := ih α' (γ' ::ₘ s₀) hdist (hlet ▸ hle)
    refine ⟨s', by simpa using hs', hs''.trans hlet.symm, ?_⟩
    rw [← hprod, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      ← mul_assoc, ← mul_assoc, hz α γ α' γ' hsum]

/-- If `α_1 + ⋯ + α_k = β_1 + ⋯ + β_k`, then `z_{α_1} ⋯ z_{α_k} = z_{β_1} ⋯ z_{β_k}`. -/
theorem relations {z : Expo σ d → K} (hz : Eqs z) (t : Multiset (Expo σ d)) :
    ∀ s : Multiset (Expo σ d), s.card = t.card → letters s = letters t →
      (s.map z).prod = (t.map z).prod := by
  induction t using Multiset.induction_on with
  | empty => intro s h _; rw [Multiset.card_eq_zero.1 h]
  | cons β t ih =>
    intro s hcard hlet
    obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1
      (by rw [hcard, Multiset.card_cons]; omega : 0 < s.card)
    obtain ⟨s₀, rfl⟩ := Multiset.exists_cons_of_mem hα
    have e1 : ∀ (γ : Expo σ d) u, letters (γ ::ₘ u) = γ.1 + letters u := fun γ u => by
      simp [letters]
    rw [e1, e1] at hlet
    obtain ⟨s', hs', hl, hp⟩ := exchange hz β _ α s₀ rfl (hlet ▸ le_self_add)
    rw [Multiset.map_cons, Multiset.prod_cons, hp, Multiset.map_cons, Multiset.prod_cons,
      ih s' (by simpa [hs'] using hcard) (add_left_cancel (hl.trans hlet))]

/-! ### Step 2: the image -/

/-- The list `x^α` of all monomials of degree `d`. -/
noncomputable def mon (d : ℕ) (x : σ → K) : Expo σ d → K := fun α => α.1.prod fun i k => x i ^ k

/-- The exponent `d ε_i`. -/
noncomputable def pure (d : ℕ) (i : σ) : Expo σ d := ⟨Finsupp.single i d, Finsupp.degree_single _ _⟩

theorem mon_pure (x : σ → K) (i : σ) : mon d x (pure d i) = x i ^ d :=
  Finsupp.prod_single_index (pow_zero _)

theorem mon_ne {x : σ → K} (hx : x ≠ 0) : mon d x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Function.ne_iff.2 ⟨pure d i, by rw [mon_pure]; exact pow_ne_zero _ hi⟩

theorem mon_smul (c : K) (x : σ → K) : mon d (c • x) = c ^ d • mon d x := by
  funext α
  simp only [mon, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  congr 1
  conv_rhs => rw [← α.2]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem mon_eqs (x : σ → K) : Eqs (mon d x) := by
  intro α β γ δ h
  simp only [mon]
  rw [← Finsupp.prod_add_index' (by simp) (by simp [pow_add]), h,
    Finsupp.prod_add_index' (by simp) (by simp [pow_add])]

/-- The Veronese map `[x] ↦ [x^α]`. -/
noncomputable def veronese (d : ℕ) (P : ℙ K (σ → K)) : ℙ K (Expo σ d → K) :=
  Projectivization.mk K (mon d P.rep) (mon_ne P.rep_ne_zero)

theorem veronese_mk (x : σ → K) (hx : x ≠ 0) :
    veronese d (Projectivization.mk K x hx) = Projectivization.mk K (mon d x) (mon_ne hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨(a : K) ^ d, ?_⟩
  rw [← mon_smul, ← ha]; rfl

theorem letters_replicate (k : ℕ) (α : Expo σ d) : letters (Multiset.replicate k α) = k • α.1 := by
  simp [letters]

theorem letters_sum {ι : Type*} (I : Finset ι) (s : ι → Multiset (Expo σ d)) :
    letters (∑ i ∈ I, s i) = ∑ i ∈ I, letters (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [letters]
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; simp [letters]

theorem prod_boxes {ι : Type*} (I : Finset ι) (z : Expo σ d → K) (k : ι → ℕ) (α : ι → Expo σ d) :
    ((∑ i ∈ I, Multiset.replicate (k i) (α i)).map z).prod = ∏ i ∈ I, z (α i) ^ k i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]; simp

theorem card_boxes [Fintype σ] (α : Expo σ d) (β : σ → Expo σ d) :
    (∑ i, Multiset.replicate (α.1 i) (β i)).card = d := by
  rw [Multiset.card_sum]
  simp only [Multiset.card_replicate]
  rw [← Finsupp.degree_eq_sum, α.2]

/-- `z_α^d` is the product of the `z_{dε_i}^{α_i}`. -/
theorem power_eq [Fintype σ] {z : Expo σ d → K} (hz : Eqs z) (α : Expo σ d) :
    z α ^ d = ∏ i, z (pure d i) ^ α.1 i := by
  classical
  have := relations hz (∑ i, Multiset.replicate (α.1 i) (pure d i)) (Multiset.replicate d α)
    (by rw [card_boxes, Multiset.card_replicate]) (by
      rw [letters_replicate, letters_sum]
      ext k
      simp [letters_replicate, pure, Finsupp.single_apply, mul_comm])
  rw [prod_boxes] at this
  simpa using this

/-- The exponent `(d-1) ε_i + ε_j`. -/
noncomputable def near (hd : 1 ≤ d) (i j : σ) : Expo σ d :=
  ⟨Finsupp.single i (d - 1) + Finsupp.single j 1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩

/-- `z_α z_{dε_0}^{d-1}` is the product of the `z_{(d-1)ε_0+ε_j}^{α_j}`. -/
theorem coordinates_eq [Fintype σ] (hd : 1 ≤ d) {z : Expo σ d → K} (hz : Eqs z) (o : σ)
    (α : Expo σ d) : z α * z (pure d o) ^ (d - 1) = ∏ j, z (near hd o j) ^ α.1 j := by
  classical
  have hsum : ∑ i, α.1 i = d := by rw [← Finsupp.degree_eq_sum, α.2]
  have := relations hz (∑ j, Multiset.replicate (α.1 j) (near hd o j))
    (α ::ₘ Multiset.replicate (d - 1) (pure d o))
    (by rw [card_boxes, Multiset.card_cons, Multiset.card_replicate]; omega) (by
      have e1 : letters (α ::ₘ Multiset.replicate (d - 1) (pure d o)) =
          α.1 + (d - 1) • (pure d o).1 := by rw [← letters_replicate]; simp [letters]
      rw [e1, letters_sum]
      ext k
      simp only [letters_replicate, near, pure, sum_apply, Finsupp.single_apply,
        add_apply, smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, hsum]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split_ifs <;> ring)
  rw [prod_boxes] at this
  simpa using this

theorem mem_range_of_eqs [Fintype σ] (hd : 1 ≤ d) {R : ℙ K (Expo σ d → K)} (hz : Eqs R.rep) :
    R ∈ Set.range (veronese d) := by
  obtain ⟨α, hα⟩ := Function.ne_iff.1 R.rep_ne_zero
  -- some `z_{dε_o}` is not zero
  obtain ⟨o, ho⟩ : ∃ o, R.rep (pure d o) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := power_eq hz α
    obtain ⟨i, hi⟩ : ∃ i, α.1 i ≠ 0 := by
      by_contra h
      push Not at h
      have := α.2
      rw [show α.1 = 0 from Finsupp.ext h, map_zero] at this
      omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hcon i, zero_pow hi])] at h1
    exact pow_ne_zero d hα h1
  -- the point `x_j = z_{(d-1)ε_o+ε_j}`
  have hoo : near hd o o = pure d o := Subtype.ext (by
    simp only [near, pure, ← Finsupp.single_add]; congr 1; omega)
  have hx : (fun j => R.rep (near hd o j)) ≠ 0 := Function.ne_iff.2 ⟨o, by simpa [hoo] using ho⟩
  refine ⟨Projectivization.mk K _ hx, ?_⟩
  rw [veronese_mk]
  conv_rhs => rw [← R.mk_rep]
  refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨R.rep (pure d o) ^ (d - 1), ?_⟩
  funext β
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, coordinates_eq hd hz o β, mon,
    Finsupp.prod_fintype _ _ (by simp)]

/-- The formula for `x_j` shows that `[x]` is determined by `z`. -/
theorem veronese_injective (hd : 1 ≤ d) :
    Function.Injective (veronese d : ℙ K (σ → K) → _) := by
  intro P Q h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
  have hnear : ∀ (x : σ → K) o j, mon d x (near hd o j) = x o ^ (d - 1) * x j := fun x o j => by
    rw [mon, near, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _),
      Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _), pow_one]
  obtain ⟨o, ho⟩ := Function.ne_iff.1 P.rep_ne_zero
  have ho : P.rep o ≠ 0 := ho
  rw [← P.mk_rep, ← Q.mk_rep]
  refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    ⟨c * Q.rep o ^ (d - 1) / P.rep o ^ (d - 1), funext fun j => ?_⟩
  have h1 := congrFun hc (near hd o j)
  rw [Pi.smul_apply, smul_eq_mul, hnear, hnear] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ ho), mul_assoc, h1,
    mul_comm]

/-- The quadratic forms that give the image. -/
def quadrics (K σ : Type*) [Field K] (d : ℕ) : Set (MvPolynomial (Expo σ d) K) :=
  {f | ∃ α β γ δ : Expo σ d, α.1 + β.1 = γ.1 + δ.1 ∧ f = X α * X β - X γ * X δ}

theorem quadrics_forms : ∀ f ∈ quadrics K σ d, ∃ e, f.IsHomogeneous e := by
  rintro _ ⟨α, β, γ, δ, -, rfl⟩
  exact ⟨1 + 1, ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
    ((isHomogeneous_X K _).mul (isHomogeneous_X K _))⟩

theorem mem_quadrics {R : ℙ K (Expo σ d → K)} : R ∈ projZeros (quadrics K σ d) ↔ Eqs R.rep := by
  constructor
  · intro h α β γ δ e
    simpa [ZeroAt, sub_eq_zero] using h _ ⟨α, β, γ, δ, e, rfl⟩
  · rintro h _ ⟨α, β, γ, δ, e, rfl⟩
    simp [ZeroAt, h α β γ δ e]

theorem range_veronese [Fintype σ] (hd : 1 ≤ d) :
    Set.range (veronese d : ℙ K (σ → K) → _) = {R | Eqs R.rep} := by
  refine Set.Subset.antisymm ?_ fun R hR => mem_range_of_eqs hd hR
  rintro _ ⟨P, rfl⟩
  refine mem_quadrics.1 fun f hf => ?_
  obtain ⟨e, he⟩ := quadrics_forms f hf
  rw [veronese, zeroAt_mk he]
  obtain ⟨α, β, γ, δ, h, rfl⟩ := hf
  simp [mon_eqs P.rep α β γ δ h]

/-! ### Step 3: hyperplanes -/

/-- The hyperplane `∑ a_α z_α = 0`. -/
def hyper {ι : Type*} [Fintype ι] (a : ι → K) : Set (ℙ K (ι → K)) := {R | ∑ i, a i * R.rep i = 0}

/-- The chart `z ↦ (z_i / ∑ a_k z_k)` of the complement of a hyperplane with `a_o ≠ 0`; the
coordinate `o` is left out. -/
noncomputable def chart {ι : Type*} [Fintype ι] (a : ι → K) (o : ι) (R : ℙ K (ι → K)) :
    {i // i ≠ o} → K := fun i => R.rep i / ∑ k, a k * R.rep k

/-- The point of the chart with the coordinates `u`; its value under `∑ a_k z_k` is `1`. -/
noncomputable def unchart {ι : Type*} [DecidableEq ι] [Fintype ι] (a : ι → K) (o : ι)
    (u : {i // i ≠ o} → K) : ι → K :=
  fun i => if h : i = o then (a o)⁻¹ * (1 - ∑ k, a k.1 * u k) else u ⟨i, h⟩

section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {a : ι → K} {o : ι}

theorem sum_split (a z : ι → K) (o : ι) :
    ∑ k, a k * z k = a o * z o + ∑ k : {i // i ≠ o}, a k.1 * z k.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ o]

theorem unchart_sum (ho : a o ≠ 0) (u : {i // i ≠ o} → K) :
    ∑ k, a k * unchart a o u k = 1 := by
  rw [sum_split a _ o]
  have : ∀ k : {i // i ≠ o}, unchart a o u k.1 = u k := fun k => by simp [unchart, k.2]
  simp only [this]
  simp [unchart, ho]

theorem unchart_ne (ho : a o ≠ 0) (u : {i // i ≠ o} → K) : unchart a o u ≠ 0 := fun h => by
  have := unchart_sum ho u
  simp [h] at this

omit [DecidableEq ι] in
theorem chart_mk (z : ι → K) (hz : z ≠ 0) (i : {i // i ≠ o}) :
    chart a o (Projectivization.mk K z hz) i = z i / ∑ k, a k * z k := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K z hz
  rw [chart, ← hc]
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (c : K), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ c.ne_zero

theorem chart_unchart (ho : a o ≠ 0) (u : {i // i ≠ o} → K) :
    chart a o (Projectivization.mk K _ (unchart_ne ho u)) = u := by
  funext i
  rw [chart_mk, unchart_sum ho, div_one]
  simp [unchart, i.2]

theorem unchart_mem (ho : a o ≠ 0) (u : {i // i ≠ o} → K) :
    Projectivization.mk K _ (unchart_ne ho u) ∈ (hyper a)ᶜ := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K _ (unchart_ne ho u)
  change ¬ _ = _
  rw [← hc]
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (c : K), ← Finset.mul_sum]
  rw [unchart_sum ho, mul_one]
  exact c.ne_zero

theorem unchart_chart (ho : a o ≠ 0) {R : ℙ K (ι → K)} (hR : R ∈ (hyper a)ᶜ) :
    Projectivization.mk K _ (unchart_ne ho (chart a o R)) = R := by
  have hR : ∑ k, a k * R.rep k ≠ 0 := hR
  conv_rhs => rw [← R.mk_rep]
  refine (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨(∑ k, a k * R.rep k)⁻¹, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h : i = o
  · subst h
    have h1 : ∑ k : {j // j ≠ i}, a k.1 * chart a i R k =
        (∑ k : {j // j ≠ i}, a k.1 * R.rep k.1) / ∑ k, a k * R.rep k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => mul_div_assoc' _ _ _
    rw [unchart, dite_eq_left rfl, h1]
    have h2 := sum_split a R.rep i
    field_simp
    linear_combination -h2
  · rw [unchart, dite_eq_right h, chart, div_eq_inv_mul]

/-- The part of a closed set in the complement of a hyperplane is closed there. -/
theorem closed_chart (ho : a o ≠ 0) {C : Set (ℙ K (ι → K))} (hC : ProjClosed C) :
    Closed (chart a o '' (C ∩ (hyper a)ᶜ)) := by
  obtain ⟨J, hJ, rfl⟩ := hC
  let p : ι → MvPolynomial {i // i ≠ o} K := fun i =>
    if h : i = o then MvPolynomial.C (a o)⁻¹ * (1 - ∑ k, MvPolynomial.C (a k.1) * X k)
      else X ⟨i, h⟩
  have hp : ∀ u F, eval u (aeval p F) = eval (unchart a o u) F := fun u F => by
    rw [← aeval_eq_eval, ← aeval_eq_eval]
    refine (congrArg (fun h : MvPolynomial ι K →ₐ[K] K => h F)
      (comp_aeval p (aeval u))).trans ?_
    congr 2
    funext i
    by_cases h : i = o
    · simp [p, unchart, h, aeval_eq_eval]
    · simp [p, unchart, h]
  refine ⟨aeval p '' J, ?_⟩
  ext u
  constructor
  · rintro ⟨R, ⟨hR, hR'⟩, rfl⟩ _ ⟨F, hF, rfl⟩
    obtain ⟨e, he⟩ := hJ F hF
    rw [hp, ← zeroAt_mk he _ (unchart_ne ho _), unchart_chart ho hR']
    exact hR F hF
  · intro hu
    refine ⟨_, ⟨fun F hF => ?_, unchart_mem ho u⟩, chart_unchart ho u⟩
    obtain ⟨e, he⟩ := hJ F hF
    rw [zeroAt_mk he, ← hp]
    exact hu _ ⟨F, hF, rfl⟩

theorem chart_bij (ho : a o ≠ 0) : Set.BijOn (chart a o) (hyper a)ᶜ Set.univ := by
  refine ⟨fun _ _ => trivial, fun R hR R' hR' h => ?_, fun u _ =>
    ⟨_, unchart_mem ho u, chart_unchart ho u⟩⟩
  have : ∀ u v : {i // i ≠ o} → K, u = v → Projectivization.mk K _ (unchart_ne ho u) =
      Projectivization.mk K _ (unchart_ne ho v) := by rintro u _ rfl; rfl
  rw [← unchart_chart ho hR, ← unchart_chart ho hR', this _ _ h]

end

/-- `f(x) = ∑ a_α x^α`. -/
theorem form_linear [Fintype (Expo σ d)] {f : MvPolynomial σ K} (hf : f.IsHomogeneous d)
    (x : σ → K) : eval x f = ∑ α : Expo σ d, f.coeff α.1 * mon d x α := by
  classical
  rw [eval_eq]
  symm
  refine Finset.sum_bij_ne_zero (fun α _ _ => α.1) (fun α _ h => ?_) (fun α _ _ β _ _ h =>
    Subtype.ext h) (fun e he h => ?_) fun α _ _ => rfl
  · exact mem_support_iff.2 (left_ne_zero_of_mul h)
  · exact ⟨⟨e, by rw [Finsupp.degree_apply, ← hf.degree_eq_sum_deg_support he]⟩,
      Finset.mem_univ _, h, rfl⟩

theorem mem_hyper [Fintype (Expo σ d)] {f : MvPolynomial σ K} (hf : f.IsHomogeneous d)
    (P : ℙ K (σ → K)) : veronese d P ∈ hyper (fun α : Expo σ d => f.coeff α.1) ↔ ZeroAt f P := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K (mon d P.rep) (mon_ne P.rep_ne_zero)
  change ∑ α : Expo σ d, f.coeff α.1 * 
    (Projectivization.mk K (mon d P.rep) (mon_ne P.rep_ne_zero)).rep α = 0 ↔ _
  rw [← hc]
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (c : K), ← Finset.mul_sum]
  rw [← form_linear hf, ZeroAt]
  simp

/-- The four exponents of degree `3` in two variables. -/
theorem cubic_exponents : ∃ e : Fin 4 ≃ Expo (Fin 2) 3,
    ∀ k, (e k).1 = Finsupp.single 0 (3 - k.1) + Finsupp.single 1 k.1 := by
  refine ⟨Equiv.ofBijective (fun k => ⟨Finsupp.single 0 (3 - k.1) + Finsupp.single 1 k.1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega⟩) ⟨?_, ?_⟩, fun k => rfl⟩
  · intro k l h
    have := DFunLike.congr_fun (congrArg Subtype.val h) 1
    exact Fin.ext (by simpa using this)
  · rintro ⟨α, hα⟩
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hα
    refine ⟨⟨α 1, by omega⟩, Subtype.ext (Finsupp.ext fun i => ?_)⟩
    fin_cases i
    · simp; omega
    · simp

/-- `geo.varieties.veronese.proof`. `Expo (Fin (n+1)) d` is the set `M`, and `veronese d` the map
`[x] ↦ [x^α]`. -/
theorem veronese_embedding (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ n d : ℕ, 1 ≤ d →
      (∀ (x : Fin (n + 1) → K) (hx : x ≠ 0), ∃ h : (fun α : Expo (Fin (n + 1)) d =>
        ∏ i, x i ^ α.1 i) ≠ 0, veronese d (Projectivization.mk K x hx) =
          Projectivization.mk K _ h) ∧
      Function.Injective (veronese d : ℙ K (Fin (n + 1) → K) → _) ∧
      Set.range (veronese d : ℙ K (Fin (n + 1) → K) → _) = {R | ∀ α β γ δ : Expo (Fin (n + 1)) d,
        α.1 + β.1 = γ.1 + δ.1 → R.rep α * R.rep β = R.rep γ * R.rep δ} ∧
      ProjClosed (Set.range (veronese d : ℙ K (Fin (n + 1) → K) → _)) ∧
      ∀ f : MvPolynomial (Fin (n + 1)) K, f ≠ 0 →
        f.IsHomogeneous d →
        ∃ (a : Expo (Fin (n + 1)) d → K) (o : Expo (Fin (n + 1)) d), a o ≠ 0 ∧
          veronese d '' {P | ZeroAt f P} = Set.range (veronese d) ∩ hyper a ∧
          Nat.card {α // α ≠ o} + 1 = Nat.card (Expo (Fin (n + 1)) d) ∧
          Set.BijOn (chart a o) (hyper a)ᶜ Set.univ ∧
          Set.InjOn (chart a o ∘ veronese d) {P | ¬ ZeroAt f P} ∧
          Closed ((chart a o ∘ veronese d) '' {P | ¬ ZeroAt f P})) ∧
    ∃ e : Fin 4 ≃ Expo (Fin 2) 3,
      (∀ k, (e k).1 = Finsupp.single 0 (3 - k.1) + Finsupp.single 1 k.1) ∧
      ∀ (s t : K) (h : ![s, t] ≠ 0),
        ∃ h' : (fun α => ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3] (e.symm α)) ≠ 0,
          veronese 3 (Projectivization.mk K ![s, t] h) = Projectivization.mk K _ h' := by
  classical
  constructor
  · intro n d hd
    have hmon : ∀ x : Fin (n + 1) → K, mon d x = fun α => ∏ i, x i ^ α.1 i := fun x =>
      funext fun α => Finsupp.prod_fintype _ _ (by simp)
    refine ⟨fun x hx => ⟨hmon x ▸ mon_ne hx, ?_⟩, veronese_injective hd, range_veronese hd, ?_, ?_⟩
    · rw [veronese_mk]; congr 1; exact hmon x
    · rw [range_veronese hd]
      exact ⟨_, quadrics_forms, by ext R; exact mem_quadrics.symm⟩
    · intro f hf0 hf
      obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 hf0
      let o : Expo (Fin (n + 1)) d := ⟨e, by
        rw [Finsupp.degree_apply, ← hf.degree_eq_sum_deg_support (mem_support_iff.2 he)]⟩
      have ho : (fun α : Expo (Fin (n + 1)) d => f.coeff α.1) o ≠ 0 := he
      have himage : veronese d '' {P | ¬ ZeroAt f P} = Set.range (veronese d) ∩
          (hyper fun α : Expo (Fin (n + 1)) d => f.coeff α.1)ᶜ := by
        ext R
        constructor
        · rintro ⟨P, hP, rfl⟩
          exact ⟨⟨P, rfl⟩, fun h => hP ((mem_hyper hf P).1 h)⟩
        · rintro ⟨⟨P, rfl⟩, h⟩
          exact ⟨P, fun h' => h ((mem_hyper hf P).2 h'), rfl⟩
      refine ⟨fun α => f.coeff α.1, o, ho, ?_, ?_, chart_bij
        (a := fun α : Expo (Fin (n + 1)) d => f.coeff α.1) (o := o) ho, ?_, ?_⟩
      · ext R
        constructor
        · rintro ⟨P, hP, rfl⟩
          exact ⟨⟨P, rfl⟩, (mem_hyper hf P).2 hP⟩
        · rintro ⟨⟨P, rfl⟩, h⟩
          exact ⟨P, (mem_hyper hf P).1 h, rfl⟩
      · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq]
        have : 0 < Fintype.card (Expo (Fin (n + 1)) d) := Fintype.card_pos_iff.2 ⟨o⟩
        omega
      · intro P hP Q hQ h
        exact veronese_injective hd ((chart_bij (a := fun α : Expo (Fin (n + 1)) d => f.coeff α.1) (o := o) ho).injOn
          (fun h => hP ((mem_hyper hf P).1 h))
          (fun h => hQ ((mem_hyper hf Q).1 h)) h)
      · rw [Set.image_comp, himage, range_veronese hd]
        exact closed_chart (a := fun α : Expo (Fin (n + 1)) d => f.coeff α.1) (o := o) ho
          (C := {R | Eqs R.rep}) ⟨_, quadrics_forms, by ext R; exact mem_quadrics.symm⟩
  · obtain ⟨e, he⟩ := cubic_exponents
    refine ⟨e, he, fun s t h => ?_⟩
    have hm : mon 3 ![s, t] = fun α => ![s ^ 3, s ^ 2 * t, s * t ^ 2, t ^ 3] (e.symm α) := by
      funext α
      obtain ⟨k, rfl⟩ := e.surjective α
      rw [Equiv.symm_apply_apply, mon, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, he]
      fin_cases k <;> simp
    refine ⟨hm ▸ mon_ne h, ?_⟩
    rw [veronese_mk]
    congr 1

end Arche.Lessons.Varieties.Veronese
