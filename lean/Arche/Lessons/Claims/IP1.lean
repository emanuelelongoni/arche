import Mathlib

/-!
Certificates for claims of the inquiry `ideal-points`
(`library/inquiries/ideal-points/mathematics.yaml`), batch IP1.
-/

namespace Arche.Lessons.Claims.IP1

open Polynomial

/-! ### Ring maps on continuous functions -/

private theorem ringHom_is_eval (φ : C(ℝ, ℝ) →+* ℝ) :
    ∀ f : C(ℝ, ℝ), φ f = f (φ (ContinuousMap.id ℝ)) := by
  intro f
  have hconst : ∀ r : ℝ, φ (ContinuousMap.const ℝ r) = r := by
    intro r
    let ψ : ℝ →+* ℝ := φ.comp (ContinuousMap.C : ℝ →+* C(ℝ, ℝ))
    have h : ψ = RingHom.id ℝ := Subsingleton.elim _ _
    exact RingHom.congr_fun h r
  set c := φ (ContinuousMap.id ℝ) with hc
  set g : C(ℝ, ℝ) := (ContinuousMap.id ℝ - ContinuousMap.const ℝ c) ^ 2
    + (f - ContinuousMap.const ℝ (φ f)) ^ 2 with hg
  have hφg : φ g = 0 := by
    rw [hg, map_add, map_pow, map_pow, map_sub, map_sub, hconst, hconst, ← hc]
    ring
  have hzero : ∃ d : ℝ, g d = 0 := by
    by_contra h
    push Not at h
    let gi : C(ℝ, ℝ) := ⟨fun x => (g x)⁻¹, g.continuous.inv₀ h⟩
    have hmul : g * gi = 1 := by
      ext x
      exact mul_inv_cancel₀ (h x)
    have := congrArg φ hmul
    rw [map_mul, map_one, hφg, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨d, hd⟩ := hzero
  have hd' : (d - c) ^ 2 + (f d - φ f) ^ 2 = 0 := by
    simpa [hg] using hd
  have h1 : (d - c) ^ 2 = 0 := by nlinarith [sq_nonneg (d - c), sq_nonneg (f d - φ f)]
  have h2 : (f d - φ f) ^ 2 = 0 := by nlinarith [sq_nonneg (d - c), sq_nonneg (f d - φ f)]
  have e1 : d = c := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    linarith
  have e2 : f d = φ f := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linarith
  rw [← e2, e1]

/-- `answers-are-places`. -/
theorem answers_are_places (φ : C(ℝ, ℝ) → ℝ)
    (hadd : ∀ f g, φ (f + g) = φ f + φ g)
    (hmul : ∀ f g, φ (f * g) = φ f * φ g)
    (hone : φ 1 = 1) :
    ∃! c : ℝ, ∀ f : C(ℝ, ℝ), φ f = f c := by
  let Φ : C(ℝ, ℝ) →+* ℝ := RingHom.mk' ⟨⟨φ, hone⟩, hmul⟩ hadd
  refine ⟨φ (ContinuousMap.id ℝ), fun f => ringHom_is_eval Φ f, ?_⟩
  intro c hc
  exact (hc (ContinuousMap.id ℝ)).symm

/-- `maps-of-functions`. -/
theorem maps_of_functions (T : C(ℝ, ℝ) →+* C(ℝ, ℝ)) :
    ∃ h : C(ℝ, ℝ), ∀ f : C(ℝ, ℝ), T f = f.comp h := by
  refine ⟨T (ContinuousMap.id ℝ), fun f => ?_⟩
  ext t
  exact ringHom_is_eval (((Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp (FunLike.coeRingHom C(ℝ, ℝ))).comp T) f

/-! ### Gluing: points of three rings of real polynomials -/

/-- The polynomials with the same value at `1` and at `-1`. -/
noncomputable def nodeRing : Subalgebra ℝ ℝ[X] :=
  AlgHom.equalizer (aeval (1 : ℝ)) (aeval (-1 : ℝ))

/-- The polynomials whose derivative vanishes at `0`. -/
noncomputable def cuspRing : Subalgebra ℝ ℝ[X] where
  carrier := {f | (derivative f).eval 0 = 0}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hf, hg]
    ring
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [derivative_add, eval_add, hf, hg, add_zero]
  algebraMap_mem' r := by
    simp

/-- The even polynomials. -/
noncomputable def evenRing : Subalgebra ℝ ℝ[X] :=
  AlgHom.equalizer (aeval (-X : ℝ[X])) (AlgHom.id ℝ ℝ[X])

private theorem mem_nodeRing (f : ℝ[X]) : f ∈ nodeRing ↔ f.eval 1 = f.eval (-1) := by
  show aeval (1 : ℝ) f = aeval (-1 : ℝ) f ↔ _
  simp only [coe_aeval_eq_eval]

private theorem mem_cuspRing (f : ℝ[X]) : f ∈ cuspRing ↔ (derivative f).eval 0 = 0 := Iff.rfl

private theorem mem_evenRing (f : ℝ[X]) : f ∈ evenRing ↔ ∀ t : ℝ, f.eval t = f.eval (-t) := by
  show aeval (-X : ℝ[X]) f = f ↔ _
  have h : aeval (-X : ℝ[X]) f = f.comp (-X) := by
    rw [comp_eq_aeval]
  rw [h]
  constructor
  · intro hf t
    have := congrArg (eval t) hf
    rw [eval_comp, eval_neg, eval_X] at this
    exact this.symm
  · intro hf
    apply Polynomial.funext
    intro t
    rw [eval_comp, eval_neg, eval_X]
    exact (hf t).symm

private theorem hom_ext_gen {S : Subalgebra ℝ ℝ[X]} {s : Set ℝ[X]}
    (hS : S = Algebra.adjoin ℝ s) (φ ψ : S →ₐ[ℝ] ℝ)
    (h : ∀ x (hx : x ∈ S), x ∈ s → φ ⟨x, hx⟩ = ψ ⟨x, hx⟩) : φ = ψ := by
  refine AlgHom.ext_of_eq_adjoin hS ?_
  intro x hx
  exact h x _ hx

private theorem node_eq : nodeRing = Algebra.adjoin ℝ {X ^ 2 - 1, X ^ 3 - X} := by
  set A := Algebra.adjoin ℝ ({X ^ 2 - 1, X ^ 3 - X} : Set ℝ[X]) with hA
  have hu : (X ^ 2 - 1 : ℝ[X]) ∈ A := Algebra.subset_adjoin (by simp)
  have hv : (X ^ 3 - X : ℝ[X]) ∈ A := Algebra.subset_adjoin (by simp)
  apply le_antisymm
  · intro f hf
    rw [mem_nodeRing] at hf
    have hmon : ∀ n : ℕ, (X ^ 2 - 1 : ℝ[X]) * X ^ n ∈ A := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n, ih with
        | 0, _ => simpa using hu
        | 1, _ =>
          have : (X ^ 2 - 1 : ℝ[X]) * X ^ 1 = X ^ 3 - X := by ring
          rw [this]; exact hv
        | m + 2, ih =>
          have : (X ^ 2 - 1 : ℝ[X]) * X ^ (m + 2)
              = ((X ^ 2 - 1) * X ^ m) * ((X ^ 2 - 1) + 1) := by ring
          rw [this]
          exact A.mul_mem (ih m (by omega)) (A.add_mem hu A.one_mem)
    have hmul : ∀ g : ℝ[X], (X ^ 2 - 1) * g ∈ A := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p q hp hq => rw [mul_add]; exact A.add_mem hp hq
      | monomial n a =>
        have : (X ^ 2 - 1 : ℝ[X]) * monomial n a = a • ((X ^ 2 - 1) * X ^ n) := by
          rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]; ring
        rw [this]
        exact A.smul_mem (hmon n) a
    set c := f.eval 1 with hc
    have h1 : (X - C 1) ∣ (f - C c) := by
      rw [dvd_iff_isRoot]; simp [hc]
    obtain ⟨g, hg⟩ := h1
    have h2 : g.eval (-1) = 0 := by
      have := congrArg (eval (-1)) hg
      simp only [eval_sub, eval_C, eval_mul, eval_X, ← hf, sub_self] at this
      have h3 : (-1 - 1 : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp this.symm).resolve_left h3
    have h4 : (X - C (-1)) ∣ g := by
      rw [dvd_iff_isRoot]; exact h2
    obtain ⟨k, hk⟩ := h4
    have : f = C c + (X ^ 2 - 1) * k := by
      have e : f - C c = (X ^ 2 - 1) * k := by
        rw [hg, hk]; simp only [map_neg, map_one]; ring
      rw [← e]; ring
    rw [this]
    exact A.add_mem (A.algebraMap_mem c) (hmul k)
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, mem_nodeRing]; simp
    · rw [SetLike.mem_coe, mem_nodeRing]; norm_num

private theorem cusp_eq : cuspRing = Algebra.adjoin ℝ {X ^ 2, X ^ 3} := by
  set A := Algebra.adjoin ℝ ({X ^ 2, X ^ 3} : Set ℝ[X]) with hA
  have hu : (X ^ 2 : ℝ[X]) ∈ A := Algebra.subset_adjoin (by simp)
  have hv : (X ^ 3 : ℝ[X]) ∈ A := Algebra.subset_adjoin (by simp)
  apply le_antisymm
  · intro f hf
    rw [mem_cuspRing] at hf
    have h1 : f.coeff 1 = 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative] at hf
      simpa using hf
    have hpow : ∀ n : ℕ, n ≠ 1 → (X ^ n : ℝ[X]) ∈ A := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        match n, ih, hn with
        | 0, _, _ => simp
        | 1, _, hn => exact absurd rfl hn
        | 2, _, _ => exact hu
        | 3, _, _ => exact hv
        | m + 4, ih, _ =>
          have : (X ^ (m + 4) : ℝ[X]) = X ^ (m + 2) * X ^ 2 := by ring
          rw [this]
          exact A.mul_mem (ih (m + 2) (by omega) (by omega)) hu
    rw [f.as_sum_range_C_mul_X_pow]
    apply sum_mem
    intro n _
    by_cases hn : n = 1
    · subst hn; rw [h1, map_zero, zero_mul]; exact A.zero_mem
    · exact A.mul_mem (A.algebraMap_mem _) (hpow n hn)
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [SetLike.mem_coe, mem_cuspRing]; simp
    · rw [SetLike.mem_coe, mem_cuspRing]; simp

private theorem even_eq : evenRing = Algebra.adjoin ℝ {X ^ 2} := by
  set A := Algebra.adjoin ℝ ({X ^ 2} : Set ℝ[X]) with hA
  have hu : (X ^ 2 : ℝ[X]) ∈ A := Algebra.subset_adjoin (by simp)
  apply le_antisymm
  · intro f hf
    have hf' : f.comp (-X) = f := by
      apply Polynomial.funext
      intro t
      rw [eval_comp, eval_neg, eval_X]
      exact ((mem_evenRing f).mp hf t).symm
    have hmon : ∀ n : ℕ, (X ^ n + (-X) ^ n : ℝ[X]) ∈ A := by
      intro n
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ho
      · have h2 : n = 2 * k := by omega
        rw [h2, (even_two_mul k).neg_pow, pow_mul]
        exact A.add_mem (A.pow_mem hu k) (A.pow_mem hu k)
      · rw [ho.neg_pow, add_neg_cancel]; exact A.zero_mem
    have hsum : ∀ g : ℝ[X], g + g.comp (-X) ∈ A := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p q hp hq =>
        have : p + q + (p + q).comp (-X) = (p + p.comp (-X)) + (q + q.comp (-X)) := by
          rw [add_comp]; ring
        rw [this]; exact A.add_mem hp hq
      | monomial n a =>
        have : monomial n a + (monomial n a).comp (-X) = a • (X ^ n + (-X) ^ n : ℝ[X]) := by
          rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, smul_eq_C_mul]; ring
        rw [this]
        exact A.smul_mem (hmon n) a
    have h2 := hsum f
    rw [hf'] at h2
    have : f = (1 / 2 : ℝ) • (f + f) := by
      rw [← two_smul ℝ f, smul_smul]; norm_num
    rw [this]
    exact A.smul_mem h2 _
  · apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, mem_evenRing]
    intro t
    simp

/-- The point of a subring given by the value at `t`. -/
noncomputable def at' (S : Subalgebra ℝ ℝ[X]) (t : ℝ) : S →ₐ[ℝ] ℝ :=
  (aeval t).comp S.val

private theorem at'_apply (S : Subalgebra ℝ ℝ[X]) (t : ℝ) (f : S) :
    at' S t f = (f : ℝ[X]).eval t := by
  simp [at', coe_aeval_eq_eval]

private theorem gluing_node :
    ∃ (u v : nodeRing), (u : ℝ[X]) = X ^ 2 - 1 ∧ (v : ℝ[X]) = X ^ 3 - X ∧
      Function.Injective (fun φ : nodeRing →ₐ[ℝ] ℝ => (φ u, φ v)) ∧
      Set.range (fun φ : nodeRing →ₐ[ℝ] ℝ => (φ u, φ v))
        = {p : ℝ × ℝ | p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)} ∧
      (∀ φ : nodeRing →ₐ[ℝ] ℝ, ∃ t : ℝ, ∀ f : nodeRing, φ f = (f : ℝ[X]).eval t) ∧
      (∀ s t : ℝ, s ≠ t →
        ((∀ f : nodeRing, (f : ℝ[X]).eval s = (f : ℝ[X]).eval t) ↔
          (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1))) := by
  have hu : (X ^ 2 - 1 : ℝ[X]) ∈ nodeRing := by rw [mem_nodeRing]; simp
  have hv : (X ^ 3 - X : ℝ[X]) ∈ nodeRing := by rw [mem_nodeRing]; norm_num
  set u : nodeRing := ⟨_, hu⟩ with hudef
  set v : nodeRing := ⟨_, hv⟩ with hvdef
  have hinj : Function.Injective (fun φ : nodeRing →ₐ[ℝ] ℝ => (φ u, φ v)) := by
    intro φ ψ h
    simp only [Prod.mk.injEq] at h
    refine hom_ext_gen node_eq φ ψ ?_
    intro x hx hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  have heq : ∀ φ : nodeRing →ₐ[ℝ] ℝ, (φ v) ^ 2 = (φ u) ^ 2 * (φ u + 1) := by
    intro φ
    have h : v ^ 2 = u ^ 2 * (u + 1) := by
      apply Subtype.ext
      show (X ^ 3 - X : ℝ[X]) ^ 2 = (X ^ 2 - 1) ^ 2 * ((X ^ 2 - 1) + 1)
      ring
    have := congrArg φ h
    simpa only [map_pow, map_mul, map_add, map_one] using this
  have hex : ∀ a b : ℝ, b ^ 2 = a ^ 2 * (a + 1) →
      ∃ t : ℝ, at' nodeRing t u = a ∧ at' nodeRing t v = b := by
    intro a b hab
    by_cases ha : a = 0
    · have hb : b = 0 := by
        subst ha
        have : b ^ 2 = 0 := by rw [hab]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨1, ?_, ?_⟩ <;> simp [at'_apply, hudef, hvdef, ha, hb]
    · have ht : (b / a) ^ 2 = a + 1 := by
        rw [div_pow, hab]; field_simp
      refine ⟨b / a, ?_, ?_⟩
      · rw [at'_apply]
        simp only [hudef, eval_sub, eval_pow, eval_X, eval_one, ht]; ring
      · rw [at'_apply]
        simp only [hvdef, eval_sub, eval_pow, eval_X]
        have : (b / a) ^ 3 - b / a = (b / a) * ((b / a) ^ 2 - 1) := by ring
        rw [this, ht]; field_simp; ring
  refine ⟨u, v, rfl, rfl, hinj, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨φ, h⟩
      simp only [Prod.mk.injEq] at h
      show b ^ 2 = a ^ 2 * (a + 1)
      rw [← h.1, ← h.2]; exact heq φ
    · intro hab
      obtain ⟨t, h1, h2⟩ := hex a b hab
      exact ⟨at' nodeRing t, by simp only [h1, h2]⟩
  · intro φ
    obtain ⟨t, h1, h2⟩ := hex _ _ (heq φ)
    have : at' nodeRing t = φ := hinj (by simp only [h1, h2])
    exact ⟨t, fun f => by rw [← this, at'_apply]⟩
  · intro s t hst
    constructor
    · intro h
      have h1 : s ^ 2 - 1 = t ^ 2 - 1 := by simpa [hudef] using h u
      have h2 : s ^ 3 - s = t ^ 3 - t := by simpa [hvdef] using h v
      have h3 : (s - t) * (s + t) = 0 := by linear_combination h1
      have h4 : s + t = 0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hst)
      have ht : t = -s := by linarith
      subst ht
      have h5 : s * ((s - 1) * (s + 1)) = 0 := by linear_combination h2 / 2
      rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd (by rw [h6]; simp) hst
      · rcases mul_eq_zero.mp h6 with h7 | h7
        · have : s = 1 := by linarith
          exact Or.inl ⟨this, by rw [this]⟩
        · have : s = -1 := by linarith
          exact Or.inr ⟨this, by rw [this]; ring⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) f
      · exact (mem_nodeRing _).mp f.2
      · exact ((mem_nodeRing _).mp f.2).symm

private theorem gluing_cusp :
    ∃ (u v : cuspRing), (u : ℝ[X]) = X ^ 2 ∧ (v : ℝ[X]) = X ^ 3 ∧
      Function.Injective (fun φ : cuspRing →ₐ[ℝ] ℝ => (φ u, φ v)) ∧
      Set.range (fun φ : cuspRing →ₐ[ℝ] ℝ => (φ u, φ v))
        = {p : ℝ × ℝ | p.2 ^ 2 = p.1 ^ 3} ∧
      Function.Bijective (fun t : ℝ => at' cuspRing t) := by
  have hu : (X ^ 2 : ℝ[X]) ∈ cuspRing := by rw [mem_cuspRing]; simp
  have hv : (X ^ 3 : ℝ[X]) ∈ cuspRing := by rw [mem_cuspRing]; simp
  set u : cuspRing := ⟨_, hu⟩ with hudef
  set v : cuspRing := ⟨_, hv⟩ with hvdef
  have hinj : Function.Injective (fun φ : cuspRing →ₐ[ℝ] ℝ => (φ u, φ v)) := by
    intro φ ψ h
    simp only [Prod.mk.injEq] at h
    refine hom_ext_gen cusp_eq φ ψ ?_
    intro x hx hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  have heq : ∀ φ : cuspRing →ₐ[ℝ] ℝ, (φ v) ^ 2 = (φ u) ^ 3 := by
    intro φ
    have h : v ^ 2 = u ^ 3 := by
      apply Subtype.ext
      show (X ^ 3 : ℝ[X]) ^ 2 = (X ^ 2) ^ 3
      ring
    have := congrArg φ h
    simpa only [map_pow] using this
  have hex : ∀ a b : ℝ, b ^ 2 = a ^ 3 →
      ∃ t : ℝ, at' cuspRing t u = a ∧ at' cuspRing t v = b := by
    intro a b hab
    by_cases ha : a = 0
    · have hb : b = 0 := by
        subst ha
        have : b ^ 2 = 0 := by rw [hab]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨0, ?_, ?_⟩ <;> simp [at'_apply, hudef, hvdef, ha, hb]
    · have ht : (b / a) ^ 2 = a := by
        rw [div_pow, hab]; field_simp
      refine ⟨b / a, ?_, ?_⟩
      · rw [at'_apply]; simp only [hudef, eval_pow, eval_X, ht]
      · rw [at'_apply]; simp only [hvdef, eval_pow, eval_X]
        have : (b / a) ^ 3 = (b / a) * (b / a) ^ 2 := by ring
        rw [this, ht]; field_simp
  refine ⟨u, v, rfl, rfl, hinj, ?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    constructor
    · rintro ⟨φ, h⟩
      simp only [Prod.mk.injEq] at h
      show b ^ 2 = a ^ 3
      rw [← h.1, ← h.2]; exact heq φ
    · intro hab
      obtain ⟨t, h1, h2⟩ := hex a b hab
      exact ⟨at' cuspRing t, by simp only [h1, h2]⟩
  · intro s t h
    have h1 : s ^ 2 = t ^ 2 := by
      simpa [at'_apply, hudef] using DFunLike.congr_fun h u
    have h2 : s ^ 3 = t ^ 3 := by
      simpa [at'_apply, hvdef] using DFunLike.congr_fun h v
    exact (Odd.pow_injective (R := ℝ) (n := 3) (by decide)) h2
  · intro φ
    obtain ⟨t, h1, h2⟩ := hex _ _ (heq φ)
    exact ⟨t, hinj (by simp only [h1, h2])⟩

private theorem gluing_even :
    ∃ u : evenRing, (u : ℝ[X]) = X ^ 2 ∧
      Function.Bijective (fun φ : evenRing →ₐ[ℝ] ℝ => φ u) ∧
      (∀ φ : evenRing →ₐ[ℝ] ℝ, φ u < 0 →
        ¬ ∃ t : ℝ, ∀ f : evenRing, φ f = (f : ℝ[X]).eval t) := by
  have hu : (X ^ 2 : ℝ[X]) ∈ evenRing := by rw [mem_evenRing]; simp
  set u : evenRing := ⟨_, hu⟩ with hudef
  refine ⟨u, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro φ ψ h
    refine hom_ext_gen even_eq φ ψ ?_
    intro x hx hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact h
  · intro a
    have hrange : evenRing = (aeval (X ^ 2 : ℝ[X])).range := by
      rw [even_eq, Algebra.adjoin_singleton_eq_range_aeval]
    have hi : Function.Injective (aeval (R := ℝ) (X ^ 2 : ℝ[X])) := by
      intro p q h
      have e : ∀ r : ℝ[X], aeval (X ^ 2 : ℝ[X]) r = expand ℝ 2 r := by
        intro r; rw [expand_eq_comp_X_pow, comp_eq_aeval]
      rw [e, e] at h
      exact expand_injective (by norm_num : 0 < 2) h
    let e := (AlgEquiv.ofInjective (aeval (X ^ 2 : ℝ[X])) hi).trans
      (Subalgebra.equivOfEq _ _ hrange.symm)
    have heX : e X = u := by
      apply Subtype.ext
      show aeval (X ^ 2 : ℝ[X]) X = X ^ 2
      rw [aeval_X]
    refine ⟨(aeval a).comp e.symm.toAlgHom, ?_⟩
    show aeval a (e.symm u) = a
    rw [← heX, e.symm_apply_apply, aeval_X]
  · rintro φ hneg ⟨t, ht⟩
    have h := ht u
    rw [h] at hneg
    simp only [hudef, eval_pow, eval_X] at hneg
    exact absurd hneg (not_lt.mpr (sq_nonneg t))

/-- `gluing`. A point of a ring of real polynomials is an `ℝ`-algebra map to `ℝ`, that is, a ring
map fixing the constants. -/
theorem gluing :
    -- the node
    (∃ R : Subalgebra ℝ ℝ[X], (∀ f, f ∈ R ↔ f.eval 1 = f.eval (-1)) ∧
      ∃ (u v : R), (u : ℝ[X]) = X ^ 2 - 1 ∧ (v : ℝ[X]) = X ^ 3 - X ∧
        Function.Injective (fun φ : R →ₐ[ℝ] ℝ => (φ u, φ v)) ∧
        Set.range (fun φ : R →ₐ[ℝ] ℝ => (φ u, φ v))
          = {p : ℝ × ℝ | p.2 ^ 2 = p.1 ^ 2 * (p.1 + 1)} ∧
        (∀ φ : R →ₐ[ℝ] ℝ, ∃ t : ℝ, ∀ f : R, φ f = (f : ℝ[X]).eval t) ∧
        (∀ s t : ℝ, s ≠ t →
          ((∀ f : R, (f : ℝ[X]).eval s = (f : ℝ[X]).eval t) ↔
            (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1)))) ∧
    -- the cusp
    (∃ R : Subalgebra ℝ ℝ[X], (∀ f, f ∈ R ↔ (derivative f).eval 0 = 0) ∧
      ∃ (u v : R), (u : ℝ[X]) = X ^ 2 ∧ (v : ℝ[X]) = X ^ 3 ∧
        Function.Injective (fun φ : R →ₐ[ℝ] ℝ => (φ u, φ v)) ∧
        Set.range (fun φ : R →ₐ[ℝ] ℝ => (φ u, φ v)) = {p : ℝ × ℝ | p.2 ^ 2 = p.1 ^ 3} ∧
        ∃ e : ℝ ≃ (R →ₐ[ℝ] ℝ), ∀ (t : ℝ) (f : R), e t f = (f : ℝ[X]).eval t) ∧
    -- the even polynomials
    (∃ R : Subalgebra ℝ ℝ[X], (∀ f, f ∈ R ↔ ∀ t : ℝ, f.eval t = f.eval (-t)) ∧
      ∃ u : R, (u : ℝ[X]) = X ^ 2 ∧
        Function.Bijective (fun φ : R →ₐ[ℝ] ℝ => φ u) ∧
        (∀ φ : R →ₐ[ℝ] ℝ, φ u < 0 → ¬ ∃ t : ℝ, ∀ f : R, φ f = (f : ℝ[X]).eval t)) := by
  refine ⟨⟨nodeRing, mem_nodeRing, gluing_node⟩, ⟨cuspRing, mem_cuspRing, ?_⟩,
    ⟨evenRing, mem_evenRing, gluing_even⟩⟩
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := gluing_cusp
  exact ⟨u, v, h1, h2, h3, h4, Equiv.ofBijective _ h5, fun t f => at'_apply _ t f⟩

/-- `magic`. -/
theorem magic (n : ℕ) (hn : n ≤ 1000) :
    (715 * (n % 7) + 364 * (n % 11) + 924 * (n % 13)) % 1001 = n := by
  omega

/-- `no-such-fraction`. -/
theorem no_such_fraction :
    ¬ ∃ a b : ℤ, b ≠ 0 ∧
      (∀ p : ℕ, p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ b → (p : ℤ) ∣ a - b) ∧
      (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ b → (p : ℤ) ∣ a + b) := by
  rintro ⟨a, b, hb, h1, h3⟩
  have big : ∀ (r : ZMod 4), IsUnit r → ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p : ZMod 4) = r :=
    fun r hr N => by
      obtain ⟨p, hp, hpp, hpr⟩ := Nat.forall_exists_prime_gt_and_eq_mod hr N
      exact ⟨p, hp, hpp, hpr⟩
  have res : ∀ (p k : ℕ), (p : ZMod 4) = (k : ZMod 4) → p % 4 = k % 4 := fun p k h =>
    (ZMod.natCast_eq_natCast_iff' p k 4).mp h
  have ndvd : ∀ (p : ℕ), b.natAbs < p → ¬ (p : ℤ) ∣ b := by
    intro p hp h
    have : p ∣ b.natAbs := Int.natCast_dvd.mp h
    exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) this) (not_le.mpr hp)
  have hab : a = b := by
    by_contra h
    obtain ⟨p, hp, hpp, hpr⟩ := big 1 isUnit_one (b.natAbs + (a - b).natAbs)
    have hp4 : p % 4 = 1 := res p 1 (by simpa using hpr)
    have hd : (p : ℤ) ∣ a - b := h1 p hpp hp4 (ndvd p (by omega))
    have : p ∣ (a - b).natAbs := Int.natCast_dvd.mp hd
    have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr h)
    have := Nat.le_of_dvd hpos this
    omega
  obtain ⟨p, hp, hpp, hpr⟩ := big 3 (by decide) (b.natAbs + 2)
  have hp4 : p % 4 = 3 := res p 3 (by simpa using hpr)
  have hd : (p : ℤ) ∣ a + b := h3 p hpp hp4 (ndvd p (by omega))
  rw [hab, ← two_mul] at hd
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hd with h | h
  · have : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · exact ndvd p (by omega) h

/-- `places-prime-ideals`. The first part allows a field in any universe. -/
theorem places_prime_ideals.{u, v} (R : Type u) [CommRing R] :
    (∀ (K : Type v) [Field K] (φ : R →+* K), (RingHom.ker φ).IsPrime) ∧
    (∀ I : Ideal R, I.IsPrime ↔
      ∃ (K : Type u) (_ : Field K) (φ : R →+* K), RingHom.ker φ = I) := by
  refine ⟨fun K _ φ => RingHom.ker_isPrime φ, fun I => ⟨fun hI => ?_, ?_⟩⟩
  · refine ⟨FractionRing (R ⧸ I), inferInstance,
      (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I), ?_⟩
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  · rintro ⟨K, _, φ, rfl⟩
    exact RingHom.ker_isPrime φ

private theorem curves_one (f : ℤ[X]) (hf : 0 < f.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n}.Infinite := by
  intro hfin
  set c := f.eval 0 with hc
  by_cases hc0 : c = 0
  · apply Nat.infinite_setOfPred_prime
    apply hfin.subset
    intro p hp
    exact ⟨hp, 0, by rw [← hc, hc0]; exact dvd_zero _⟩
  set N : ℕ := ∏ p ∈ hfin.toFinset, p with hN
  have hN0 : (N : ℤ) ≠ 0 := by
    have : N ≠ 0 := by
      rw [hN, Finset.prod_ne_zero_iff]
      intro p hp
      exact (hfin.mem_toFinset.mp hp).1.ne_zero
    exact_mod_cast this
  have hcN : c * (N : ℤ) ≠ 0 := mul_ne_zero hc0 hN0
  have hbad : ∀ d : ℤ, {m : ℤ | f.eval (c * N * m) = d}.Finite := by
    intro d
    have hne : f - C d ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h, natDegree_C] at hf
      exact lt_irrefl 0 hf
    have hroots : {x : ℤ | (f - C d).IsRoot x}.Finite := finite_setOfPred_isRoot hne
    have : {m : ℤ | f.eval (c * N * m) = d} = (fun m => c * N * m) ⁻¹' {x | (f - C d).IsRoot x} := by
      ext m
      simp [IsRoot, sub_eq_zero]
    rw [this]
    exact hroots.preimage (mul_right_injective₀ hcN).injOn
  obtain ⟨m, hm⟩ := ((hbad c).union (hbad (-c))).exists_notMem
  rw [Set.mem_union, not_or] at hm
  obtain ⟨hm1, hm2⟩ := hm
  simp only [Set.mem_ofPred_eq] at hm1 hm2
  obtain ⟨k, hk⟩ : (c * N * m - 0) ∣ (f.eval (c * N * m) - f.eval 0) :=
    f.sub_dvd_eval_sub _ _
  set w : ℤ := 1 + N * m * k with hw
  have hval : f.eval (c * N * m) = c * w := by
    rw [← hc, sub_zero] at hk
    rw [hw]; linear_combination hk
  have hw1 : w.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h | h
    · apply hm1; rw [hval, h]; simp
    · apply hm2; rw [hval, h]; simp
  obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd hw1
  have hpw' : (p : ℤ) ∣ w := Int.natCast_dvd.mpr hpw
  have hmem : p ∈ hfin.toFinset := by
    rw [hfin.mem_toFinset]
    exact ⟨hp, c * N * m, by rw [hval]; exact hpw'.mul_left _⟩
  have hpN : (p : ℤ) ∣ (N : ℤ) := by
    exact_mod_cast (Finset.dvd_prod_of_mem (fun q => q) hmem)
  have h1 : (p : ℤ) ∣ 1 := by
    have : (1 : ℤ) = w - N * m * k := by rw [hw]; ring
    rw [this]
    exact dvd_sub hpw' ((hpN.mul_right _).mul_right _)
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

private theorem curves_two (f g : ℤ[X])
    (h : ∀ d : ℚ[X], d ∣ f.map (Int.castRingHom ℚ) → d ∣ g.map (Int.castRingHom ℚ) →
      d.natDegree = 0) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  classical
  set F := f.map (Int.castRingHom ℚ) with hF
  set G := g.map (Int.castRingHom ℚ) with hG
  have hcop : IsCoprime F G := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    have h0 : EuclideanDomain.gcd F G ≠ 0 := by
      intro h0
      rw [EuclideanDomain.gcd_eq_zero_iff] at h0
      have := h X (by rw [h0.1]; exact dvd_zero _) (by rw [h0.2]; exact dvd_zero _)
      simp at this
    have hdeg := h _ (EuclideanDomain.gcd_dvd_left F G) (EuclideanDomain.gcd_dvd_right F G)
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree h0, hdeg]
    rfl
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨t, ht, htb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  set A := IsLocalization.integerNormalization (nonZeroDivisors ℤ) a
  set B := IsLocalization.integerNormalization (nonZeroDivisors ℤ) b
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
  have hsa' : A.map (Int.castRingHom ℚ) = C (s : ℚ) * a := by
    rw [← algebraMap_int_eq, hsa, ← smul_eq_C_mul]
    exact (Int.cast_smul_eq_zsmul ℚ s a).symm
  have htb' : B.map (Int.castRingHom ℚ) = C (t : ℚ) * b := by
    rw [← algebraMap_int_eq, htb, ← smul_eq_C_mul]
    exact (Int.cast_smul_eq_zsmul ℚ t b).symm
  have key : (C t * A) * f + (C s * B) * g = C (s * t) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hsa', htb', ← hF, ← hG,
      Int.coe_castRingHom, map_mul]
    linear_combination (C (s : ℚ) * C (t : ℚ)) * hab
  have hst : s * t ≠ 0 := mul_ne_zero hs0 ht0
  apply (Finset.finite_toSet (s * t).natAbs.primeFactors).subset
  rintro p ⟨hp, n, h1, h2⟩
  rw [Finset.mem_coe, Nat.mem_primeFactors]
  refine ⟨hp, ?_, Int.natAbs_ne_zero.mpr hst⟩
  have := congrArg (eval n) key
  simp only [eval_add, eval_mul, eval_C] at this
  apply Int.natCast_dvd.mp
  rw [← this]
  exact dvd_add (h1.mul_left _) (h2.mul_left _)

/-- `curves`. -/
theorem curves (f g : ℤ[X]) :
    (0 < f.natDegree → {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n}.Infinite) ∧
    ((∀ d : ℚ[X], d ∣ f.map (Int.castRingHom ℚ) → d ∣ g.map (Int.castRingHom ℚ) →
        d.natDegree = 0) →
      {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite) :=
  ⟨curves_one f, curves_two f g⟩

/-- `meeting`. -/
theorem meeting (p : ℕ) [Fact p.Prime] :
    ((7 : ZMod p) ^ 2 + 1 = 0 ↔ p = 2 ∨ p = 5) ∧
    (p ≠ 2 → ∀ x : ZMod p, 2 * x - 1 = 0 ↔ x = (((p + 1) / 2 : ℕ) : ZMod p)) ∧
    (p = 2 → ∀ x : ZMod p, 2 * x - 1 ≠ 0) := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, ?_, ?_⟩
  · have e : (7 : ZMod p) ^ 2 + 1 = ((2 * 5 ^ 2 : ℕ) : ZMod p) := by push_cast; ring
    rw [e, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h))
    · rintro (rfl | rfl) <;> decide
  · intro h2 x
    have hodd : p % 2 = 1 := hp.eq_one_or_self_of_dvd 2 |> fun h => by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
      · rcases h (Nat.dvd_of_mod_eq_zero h0) with h' | h'
        · exact absurd h' (by norm_num)
        · exact absurd h'.symm h2
      · exact h0
    have hhalf : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
      have : 2 * ((p + 1) / 2) = p + 1 := by omega
      have := congrArg (fun n : ℕ => (n : ZMod p)) this
      simpa using this
    constructor
    · intro h
      linear_combination (((p + 1) / 2 : ℕ) : ZMod p) * h - x * hhalf
    · rintro rfl
      rw [hhalf, sub_self]
  · intro h2 x hx
    have h0 : ((2 : ℕ) : ZMod p) = 0 := by rw [ZMod.natCast_eq_zero_iff, h2]
    rw [Nat.cast_ofNat] at h0
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at hx
    exact one_ne_zero hx

end Arche.Lessons.Claims.IP1
