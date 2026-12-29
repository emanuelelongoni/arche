import Mathlib

/-!
Certificates for claims of the long inquiry `kill` (`library/inquiries/kill`), batch KI3.
-/

namespace Arche.Lessons.Claims.KI3

/-! ## Small change -/

/-- A purse: cents, nickels, dimes, quarters. -/
abbrev Purse := ℕ × ℕ × ℕ × ℕ

/-- The first three exchanges. -/
inductive Step3 : Purse → Purse → Prop
  | cents (c n d q : ℕ) : Step3 (c + 5, n, d, q) (c, n + 1, d, q)
  | nickels (c n d q : ℕ) : Step3 (c, n + 2, d, q) (c, n, d + 1, q)
  | mixed (c n d q : ℕ) : Step3 (c, n + 1, d + 2, q) (c, n, d, q + 1)

/-- All four exchanges. -/
inductive Step4 : Purse → Purse → Prop
  | three {a b : Purse} : Step3 a b → Step4 a b
  | dimes (c n d q : ℕ) : Step4 (c, n, d + 3, q) (c, n + 1, d, q + 1)

def count (p : Purse) : ℕ := p.1 + p.2.1 + p.2.2.1 + p.2.2.2

def value (p : Purse) : ℕ := p.1 + 5 * p.2.1 + 10 * p.2.2.1 + 25 * p.2.2.2

def Stuck (p : Purse) : Prop := ∀ p', ¬ Step4 p p'

lemma step4_spec {a b : Purse} (h : Step4 a b) : count b < count a ∧ value b = value a := by
  cases h with
  | three h => cases h <;> simp [count, value] <;> omega
  | dimes => simp [count, value]; omega

lemma reach_spec {a b : Purse} (h : Relation.ReflTransGen Step4 a b) :
    count b ≤ count a ∧ value b = value a := by
  induction h with
  | refl => exact ⟨le_rfl, rfl⟩
  | tail _ h ih =>
    have := step4_spec h
    exact ⟨by omega, by omega⟩

lemma exists_end (p : Purse) : ∃ e, Relation.ReflTransGen Step4 p e ∧ Stuck e := by
  induction h : count p using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    by_cases hs : Stuck p
    · exact ⟨p, .refl, hs⟩
    · simp only [Stuck, not_forall, not_not] at hs
      obtain ⟨p', hp'⟩ := hs
      obtain ⟨e, he, hse⟩ := ih (count p') (h ▸ (step4_spec hp').1) p' rfl
      exact ⟨e, .head hp' he, hse⟩

lemma stuck_bounds {p : Purse} (h : Stuck p) :
    p.1 ≤ 4 ∧ p.2.1 ≤ 1 ∧ p.2.2.1 ≤ 2 ∧ (p.2.1 = 0 ∨ p.2.2.1 ≤ 1) := by
  obtain ⟨c, n, d, q⟩ := p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> by_contra hc
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 5 := ⟨c - 5, by omega⟩
    exact h _ (.three (.cents _ _ _ _))
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    exact h _ (.three (.nickels _ _ _ _))
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
    exact h _ (.dimes _ _ _ _)
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    exact h _ (.three (.mixed _ _ _ _))

lemma stuck_unique {a b : Purse} (ha : Stuck a) (hb : Stuck b) (h : value a = value b) :
    a = b := by
  have h1 := stuck_bounds ha
  have h2 := stuck_bounds hb
  obtain ⟨c, n, d, q⟩ := a
  obtain ⟨c', n', d', q'⟩ := b
  simp only [value] at h h1 h2
  obtain ⟨hc, hn, hd, hnd⟩ := h1
  obtain ⟨hc', hn', hd', hnd'⟩ := h2
  have key : n = n' ∧ d = d' ∧ c = c' ∧ q = q' := by
    interval_cases n <;> interval_cases d <;> interval_cases n' <;> interval_cases d' <;> omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key
  rfl

/-- A purse with at most four coins, other than two nickels and two dimes, allows at most one
of the first three exchanges. -/
lemma step3_det {p a b : Purse} (hc : count p ≤ 4) (hp : p ≠ (0, 2, 2, 0))
    (ha : Step3 p a) (hb : Step3 p b) : a = b := by
  cases ha <;> cases hb <;> simp [count, Prod.ext_iff] at hc hp ⊢ <;> omega

lemma step3_four {a b : Purse} (h : Step3 a b) : count b < count a :=
  (step4_spec (.three h)).1

lemma end3_unique {p e₁ e₂ : Purse} (hc : count p ≤ 4) (hp : p ≠ (0, 2, 2, 0))
    (h₁ : Relation.ReflTransGen Step3 p e₁) (s₁ : ∀ x, ¬ Step3 e₁ x)
    (h₂ : Relation.ReflTransGen Step3 p e₂) (s₂ : ∀ x, ¬ Step3 e₂ x) : e₁ = e₂ := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases h₂.cases_head with h | ⟨b, hb, _⟩
    · exact h
    · exact absurd hb (s₁ b)
  | head ha _ ih =>
    rcases h₂.cases_head with h | ⟨b, hb, hbe⟩
    · exact absurd (h ▸ ha) (s₂ _)
    · have hab := step3_det hc hp ha hb
      subst hab
      have := step3_four ha
      refine ih (by omega) ?_ hbe
      rintro rfl
      simp [count] at this hc
      omega

/-- With fewer than thirty cents the first three exchanges have only one end. -/
lemma end3_unique_small {p e₁ e₂ : Purse} (hv : value p < 30)
    (h₁ : Relation.ReflTransGen Step3 p e₁) (s₁ : ∀ x, ¬ Step3 e₁ x)
    (h₂ : Relation.ReflTransGen Step3 p e₂) (s₂ : ∀ x, ¬ Step3 e₂ x) : e₁ = e₂ := by
  have val : ∀ e, Relation.ReflTransGen Step3 p e → value e = value p := fun e h =>
    (reach_spec (Relation.ReflTransGen.lift id (fun _ _ h => Step4.three h) _ _ h)).2
  have stuck : ∀ e : Purse, value e < 30 → (∀ x, ¬ Step3 e x) → Stuck e := by
    intro e he s x hx
    cases hx with
    | three h => exact s _ h
    | dimes c n d q => simp [value] at he; omega
  exact stuck_unique (stuck _ (val _ h₁ ▸ hv) s₁) (stuck _ (val _ h₂ ▸ hv) s₂)
    (by rw [val _ h₁, val _ h₂])

/-- small-change -/
theorem smallChange :
    (∀ p : Purse, ∃! e, Relation.ReflTransGen Step4 p e ∧ Stuck e) ∧
    (∀ p e : Purse, Relation.ReflTransGen Step4 p e → Stuck e →
      ∀ p' : Purse, value p' = value p → count e ≤ count p') ∧
    (∃ e₁ e₂ : Purse, e₁ ≠ e₂ ∧
      Relation.ReflTransGen Step3 (0, 2, 2, 0) e₁ ∧ (∀ x, ¬ Step3 e₁ x) ∧
      Relation.ReflTransGen Step3 (0, 2, 2, 0) e₂ ∧ (∀ x, ¬ Step3 e₂ x)) ∧
    (count (0, 2, 2, 0) = 4 ∧ value (0, 2, 2, 0) = 30 ∧
      ∀ p e₁ e₂ : Purse, e₁ ≠ e₂ →
        Relation.ReflTransGen Step3 p e₁ → (∀ x, ¬ Step3 e₁ x) →
        Relation.ReflTransGen Step3 p e₂ → (∀ x, ¬ Step3 e₂ x) →
        4 ≤ count p ∧ 30 ≤ value p ∧ (count p = 4 → p = (0, 2, 2, 0))) := by
  refine ⟨fun p => ?_, fun p e hpe he p' hv => ?_, ?_, by decide, by decide, ?_⟩
  · obtain ⟨e, he, hs⟩ := exists_end p
    refine ⟨e, ⟨he, hs⟩, fun e' ⟨he', hs'⟩ => stuck_unique hs' hs ?_⟩
    rw [(reach_spec he).2, (reach_spec he').2]
  · obtain ⟨e', he', hs'⟩ := exists_end p'
    have h1 := reach_spec he'
    have : e' = e := stuck_unique hs' he (by rw [h1.2, hv, (reach_spec hpe).2])
    exact this ▸ h1.1
  · refine ⟨(0, 0, 3, 0), (0, 1, 0, 1), by decide, ?_, ?_, ?_, ?_⟩
    · exact .single (.nickels 0 0 2 0)
    · intro x h; cases h
    · exact .single (.mixed 0 1 0 0)
    · intro x h; cases h
  · intro p e₁ e₂ ne h₁ s₁ h₂ s₂
    have four : count p ≤ 4 → p = (0, 2, 2, 0) := fun hc => by
      by_contra hp
      exact ne (end3_unique hc hp h₁ s₁ h₂ s₂)
    refine ⟨?_, ?_, fun h => four h.le⟩
    · by_contra hc
      have := four (by omega)
      subst this
      exact hc (by decide)
    · by_contra hv
      exact ne (end3_unique_small (by omega) h₁ s₁ h₂ s₂)

/-! ## Decide -/

section Decide

open MvPolynomial

noncomputable def decideIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2 - X 1, X 0 * X 1 - 1}

/-- decide -/
theorem decideBasis :
    let x : MvPolynomial (Fin 2) ℚ ⧸ decideIdeal := Ideal.Quotient.mk _ (X 0);
    let y : MvPolynomial (Fin 2) ℚ ⧸ decideIdeal := Ideal.Quotient.mk _ (X 1);
    LinearIndependent ℚ ![1, x, y] ∧ Submodule.span ℚ (Set.range ![1, x, y]) = ⊤ ∧
      x ^ 3 = 1 := by
  intro x y
  have h1 : x ^ 2 = y := by
    have : Ideal.Quotient.mk decideIdeal (X 0 ^ 2 - X 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_pow, sub_eq_zero] at this
    exact this
  have h2 : x * y = 1 := by
    have : Ideal.Quotient.mk decideIdeal (X 0 * X 1 - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_mul, map_one, sub_eq_zero] at this
    exact this
  have h3 : x ^ 3 = 1 := by rw [pow_succ', h1, h2]
  refine ⟨?_, ?_, h3⟩
  · -- map to `ℚ[t]/(t³ - 1)`
    let f : Polynomial ℚ := Polynomial.X ^ 3 - 1
    have hf : f.Monic := by
      have := Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 3) (by norm_num)
      simpa [f] using this
    have hdeg : f.natDegree = 3 := by
      have := Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (1 : ℚ))
      simpa [f] using this
    let t : AdjoinRoot f := AdjoinRoot.root f
    have ht : t ^ 3 = 1 := by
      have := AdjoinRoot.eval₂_root f
      simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one,
        sub_eq_zero] at this
      exact this
    let g : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AdjoinRoot f := aeval ![t, t ^ 2]
    have hg : ∀ p ∈ decideIdeal, g p = 0 := by
      intro p hp
      have : decideIdeal ≤ RingHom.ker g.toRingHom := by
        rw [decideIdeal, Ideal.span_le]
        rintro q (rfl | rfl)
        · simp [g]
        · have : t * t ^ 2 = 1 := by rw [← pow_succ']; exact ht
          simp [g, this]
      exact this hp
    let G := Ideal.Quotient.liftₐ decideIdeal g hg
    have hGx : G x = t := by
      change g (X 0) = t
      simp [g]
    have hGy : G y = t ^ 2 := by
      change g (X 1) = t ^ 2
      simp [g]
    apply LinearIndependent.of_comp G.toLinearMap
    have hb := (AdjoinRoot.powerBasis' hf).basis.linearIndependent
    have hdim : (AdjoinRoot.powerBasis' hf).dim = 3 := by
      rw [AdjoinRoot.powerBasis'_dim, hdeg]
    have h' := hb.comp (Fin.cast hdim.symm) (Fin.cast_injective _)
    convert h' using 1
    funext i
    rw [Function.comp_apply, Function.comp_apply, PowerBasis.coe_basis]
    change G (![1, x, y] i) = t ^ (i : ℕ)
    fin_cases i <;> simp [hGx, hGy]
  · have h4 : y * y = x := by
      calc y * y = x ^ 3 * x := by rw [← h1]; ring
        _ = x := by rw [h3, one_mul]
    set S := Submodule.span ℚ (Set.range ![1, x, y]) with hS
    have m1 : (1 : MvPolynomial (Fin 2) ℚ ⧸ decideIdeal) ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have mx : x ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have my : y ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have closed : ∀ z, (∀ i, z * ![1, x, y] i ∈ S) → ∀ s ∈ S, z * s ∈ S := by
      intro z hz s hs
      have : S ≤ S.comap (LinearMap.mulLeft ℚ z) := by
        conv_lhs => rw [hS]
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hz i
      exact this hs
    have cx : ∀ s ∈ S, x * s ∈ S := closed x (fun i => by
      fin_cases i
      · simpa using mx
      · simpa [← pow_two, h1] using my
      · simpa [h2] using m1)
    have cy : ∀ s ∈ S, y * s ∈ S := closed y (fun i => by
      fin_cases i
      · simpa using my
      · simpa [mul_comm y x, h2] using m1
      · simpa [h4] using mx)
    have all : ∀ p : MvPolynomial (Fin 2) ℚ, Ideal.Quotient.mk decideIdeal p ∈ S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have : Ideal.Quotient.mk decideIdeal (C a) = a • 1 := by
          rw [← Algebra.algebraMap_eq_smul_one]; rfl
        rw [this]; exact S.smul_mem _ m1
      | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, mul_comm]
        fin_cases i
        · exact cx _ hp
        · exact cy _ hp
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact all p

end Decide

/-! ## A table with square zero -/

section SquareZero

open MvPolynomial

/-- square-zero -/
theorem squareZero :
    let a : MvPolynomial (Fin 4) ℚ := X 0;
    let b : MvPolynomial (Fin 4) ℚ := X 1;
    let c : MvPolynomial (Fin 4) ℚ := X 2;
    let d : MvPolynomial (Fin 4) ℚ := X 3;
    let I : Ideal (MvPolynomial (Fin 4) ℚ) :=
      Ideal.span {a ^ 2 + b * c, b * (a + d), c * (a + d), b * c + d ^ 2};
    (a + d) ^ 3 ∈ I ∧ (a + d) ^ 2 ∉ I ∧
      ∀ (K : Type*) [Field K] (M : Matrix (Fin 2) (Fin 2) K), M * M = 0 → M.trace = 0 := by
  intro a b c d I
  refine ⟨?_, ?_, ?_⟩
  · have g1 : a ^ 2 + b * c ∈ I := Ideal.subset_span (by simp)
    have g2 : b * (a + d) ∈ I := Ideal.subset_span (by simp)
    have g4 : b * c + d ^ 2 ∈ I := Ideal.subset_span (by simp)
    -- with `t = a + d`: `t (a - d)` is in `I`, and `t³` follows
    have key : (a + d) ^ 3 =
        (a + 3 * d) * ((a ^ 2 + b * c) - (b * c + d ^ 2)) + 4 * d ^ 2 * (a + d) := by ring
    have key2 : 4 * d ^ 2 * (a + d) =
        4 * (a + d) * (b * c + d ^ 2) - 4 * c * (b * (a + d)) := by ring
    rw [key, key2]
    exact I.add_mem (I.mul_mem_left _ (I.sub_mem g1 g4))
      (I.sub_mem (I.mul_mem_left _ g4) (I.mul_mem_left _ g2))
  · intro h
    let u : DualNumber (DualNumber ℚ) := TrivSqZeroExt.inl DualNumber.eps
    let v : DualNumber (DualNumber ℚ) := DualNumber.eps
    have hu : u * u = 0 := by
      simp only [u, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps, TrivSqZeroExt.inl_zero]
    have hv : v * v = 0 := DualNumber.eps_mul_eps
    let g : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] DualNumber (DualNumber ℚ) := aeval ![u, 0, 0, v]
    have hg : I ≤ RingHom.ker g.toRingHom := by
      rw [Ideal.span_le]
      rintro p (rfl | rfl | rfl | rfl)
      · simp [g, a, b, c, pow_two, hu]
      · simp [g, b]
      · simp [g, c]
      · simp [g, b, c, d, pow_two, hv]
    have h0 : g ((a + d) ^ 2) = 0 := hg h
    have h1 : (u + v) ^ 2 = 0 := by simpa [g, a, d] using h0
    have h2 : u * v + u * v = 0 := by
      have : (u + v) ^ 2 = u * u + v * v + (u * v + u * v) := by ring
      rw [this, hu, hv] at h1
      simpa using h1
    have h3 := congrArg (fun z => TrivSqZeroExt.snd (TrivSqZeroExt.snd z)) h2
    simp [u, v] at h3
  · intro K _ M hM
    have e : ∀ i j : Fin 2, M i 0 * M 0 j + M i 1 * M 1 j = 0 := by
      intro i j
      have := congrFun (congrFun hM i) j
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [Matrix.trace_fin_two]
    by_contra ht
    have hb : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e 0 1
      exact (mul_eq_zero.1 this).resolve_right ht
    have ha : M 0 0 = 0 := by
      have : M 0 0 * M 0 0 = 0 := by linear_combination e 0 0 - M 1 0 * hb
      exact mul_self_eq_zero.1 this
    have hd : M 1 1 = 0 := by
      have : M 1 1 * M 1 1 = 0 := by linear_combination e 1 1 - M 1 0 * hb
      exact mul_self_eq_zero.1 this
    exact ht (by rw [ha, hd, add_zero])

end SquareZero

/-! ## What fields see -/

universe u in
/-- fields-see -/
theorem fieldsSee {R : Type u} [CommRing R] {k : ℕ} (a : Fin k → R) (f : R) :
    (∀ (K : Type u) [Field K] (φ : R →+* K), (∀ i, φ (a i) = 0) → φ f = 0) ↔
      ∃ m : ℕ, 1 ≤ m ∧ f ^ m ∈ Ideal.span (Set.range a) := by
  constructor
  · intro h
    have hf : f ∈ (Ideal.span (Set.range a)).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hP, hPp⟩
      have hzero : ∀ x : R, algebraMap (R ⧸ P) (FractionRing (R ⧸ P))
          (Ideal.Quotient.mk P x) = 0 ↔ x ∈ P := by
        intro x
        rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))),
          Ideal.Quotient.eq_zero_iff_mem]
      have := h (FractionRing (R ⧸ P))
        ((algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P))
        (fun i => (hzero _).2 (hP (Ideal.subset_span ⟨i, rfl⟩)))
      exact (hzero f).1 this
    obtain ⟨m, hm⟩ := hf
    exact ⟨m + 1, Nat.succ_le_succ (Nat.zero_le _), by
      rw [pow_succ]; exact Ideal.mul_mem_right _ _ hm⟩
  · rintro ⟨m, _, hm⟩ K _ φ hφ
    have hle : Ideal.span (Set.range a) ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hφ i
    have : φ (f ^ m) = 0 := hle hm
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this

/-! ## Two equations -/

/-- two-equations -/
theorem twoEquations (x y z : ℂ) :
    [∃ t : ℂ, x = t ^ 3 ∧ y = t ^ 4 ∧ z = t ^ 5,
      y ^ 2 = x * z ∧ x ^ 3 = y * z ∧ z ^ 2 = x ^ 2 * y,
      y ^ 2 = x * z ∧ x ^ 5 + z ^ 3 = 2 * x ^ 2 * y * z].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨t, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring
  tfae_have 2 → 3 := by
    rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by linear_combination x ^ 2 * h2 + z * h3⟩
  tfae_have 3 → 1 := by
    rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        have : y ^ 2 = 0 := by rw [h1, zero_mul]
        exact eq_zero_of_pow_eq_zero this
      have hz : z = 0 := by
        have : z ^ 3 = 0 := by simpa using h2
        exact eq_zero_of_pow_eq_zero this
      exact ⟨0, by simp [hy, hz]⟩
    · have h4 : (x ^ 3 - y * z) ^ 2 = 0 := by
        linear_combination x * h2 + z ^ 2 * h1
      have h5 : x ^ 3 = y * z := sub_eq_zero.1 (eq_zero_of_pow_eq_zero h4)
      refine ⟨y / x, ?_⟩
      have hz : z = (y / x) ^ 2 * x := by
        field_simp
        linear_combination -h1
      have hx3 : x = (y / x) ^ 3 := by
        have : x ^ 2 * x = x ^ 2 * (y / x) ^ 3 := by
          have e : y * z = (y / x) ^ 3 * x ^ 2 := by
            rw [hz]; field_simp
          linear_combination h5 + e
        exact mul_left_cancel₀ (pow_ne_zero 2 hx) this
      have hy : y = (y / x) * x := by field_simp
      refine ⟨hx3, ?_, ?_⟩
      · calc y = (y / x) * x := hy
          _ = (y / x) * (y / x) ^ 3 := by rw [← hx3]
          _ = (y / x) ^ 4 := by ring
      · calc z = (y / x) ^ 2 * x := hz
          _ = (y / x) ^ 2 * (y / x) ^ 3 := by rw [← hx3]
          _ = (y / x) ^ 5 := by ring
  tfae_finish

/-! ## Three equations are needed -/

section Three

open MvPolynomial

noncomputable def path : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.X ^ 3, Polynomial.X ^ 4, Polynomial.X ^ 5]

def weight (d : Fin 3 →₀ ℕ) : ℕ := 3 * d 0 + 4 * d 1 + 5 * d 2

lemma path_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    path (monomial d c) = Polynomial.C c * Polynomial.X ^ weight d := by
  rw [path, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_three]
  simp [weight, pow_add, pow_mul, Polynomial.C_eq_algebraMap]

/-- Each weight up to `7` belongs to one term only. -/
lemma weight_inj {d e : Fin 3 →₀ ℕ} (h : weight d = weight e) (h7 : weight e ≤ 7) : d = e := by
  unfold weight at h h7
  have h0 : e 0 ≤ 2 := by omega
  have h1 : e 1 ≤ 1 := by omega
  have h2 : e 2 ≤ 1 := by omega
  have d0 : d 0 ≤ 2 := by omega
  have d1 : d 1 ≤ 1 := by omega
  have d2 : d 2 ≤ 1 := by omega
  have : d 0 = e 0 ∧ d 1 = e 1 ∧ d 2 = e 2 := by
    interval_cases he0 : e 0 <;> interval_cases he1 : e 1 <;> interval_cases he2 : e 2 <;>
      interval_cases hd0 : d 0 <;> interval_cases hd1 : d 1 <;> interval_cases hd2 : d 2 <;> omega
  ext i
  fin_cases i
  exacts [this.1, this.2.1, this.2.2]

lemma coeff_low {p : MvPolynomial (Fin 3) ℂ} (hp : path p = 0) {e : Fin 3 →₀ ℕ}
    (he : weight e ≤ 7) : p.coeff e = 0 := by
  have key : ∀ q : MvPolynomial (Fin 3) ℂ, (path q).coeff (weight e) = q.coeff e := by
    intro q
    induction q using MvPolynomial.induction_on' with
    | monomial d c =>
      rw [path_monomial, Polynomial.coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
      by_cases h : e = d
      · simp [h]
      · rw [ite_eq_right h, ite_eq_right]
        exact fun hw => h (weight_inj hw.symm he).symm
    | add q r hq hr =>
      rw [map_add, Polynomial.coeff_add, hq, hr, AddMonoidAlgebra.coeff_add, FunLike.coe_add,
        Pi.add_apply]
  rw [← key, hp, Polynomial.coeff_zero]

lemma coeff_mul_ker {p : MvPolynomial (Fin 3) ℂ} (hp : path p = 0)
    (r : MvPolynomial (Fin 3) ℂ) {m : Fin 3 →₀ ℕ} (hm : weight m ≤ 10) :
    (r * p).coeff m = r.coeff 0 * p.coeff m := by
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, m)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_add] at hab
      exact hne (Prod.ext rfl hab)
    have hw : weight m = weight a + weight b := by
      rw [← hab]; simp [weight]; ring
    have ha3 : 3 ≤ weight a := by
      by_contra hc
      apply ha
      exact weight_inj (e := 0) (by simp [weight] at hc ⊢; omega) (by simp [weight])
    rw [coeff_low hp (e := b) (by omega), mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add m)) h

noncomputable def threeCoeffs (p : MvPolynomial (Fin 3) ℂ) : Fin 3 → ℂ :=
  ![p.coeff (Finsupp.single 1 2), p.coeff (Finsupp.single 0 3), p.coeff (Finsupp.single 2 2)]

lemma threeCoeffs_mul {p : MvPolynomial (Fin 3) ℂ} (hp : path p = 0)
    (r : MvPolynomial (Fin 3) ℂ) : threeCoeffs (r * p) = r.coeff 0 • threeCoeffs p := by
  funext i
  fin_cases i <;> simp [threeCoeffs] <;>
    exact coeff_mul_ker hp r (by simp [weight])

/-- three-needed -/
theorem threeNeeded (f g : MvPolynomial (Fin 3) ℂ) :
    RingHom.ker path.toRingHom ≠ Ideal.span {f, g} := by
  intro h
  have hf : path f = 0 := by
    have : f ∈ RingHom.ker path.toRingHom := h ▸ Ideal.subset_span (by simp)
    exact this
  have hg : path g = 0 := by
    have : g ∈ RingHom.ker path.toRingHom := h ▸ Ideal.subset_span (by simp)
    exact this
  have mem : ∀ q, path q = 0 →
      threeCoeffs q ∈ Submodule.span ℂ (Set.range ![threeCoeffs f, threeCoeffs g]) := by
    intro q hq
    have : q ∈ Ideal.span {f, g} := h ▸ (show q ∈ RingHom.ker path.toRingHom from hq)
    obtain ⟨r, s, hrs⟩ := Ideal.mem_span_pair.1 this
    have hadd : threeCoeffs (r * f + s * g) = threeCoeffs (r * f) + threeCoeffs (s * g) := by
      funext i; fin_cases i <;> simp [threeCoeffs]
    rw [← hrs, hadd, threeCoeffs_mul hf, threeCoeffs_mul hg]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  -- the three equations of the path
  let g1 : MvPolynomial (Fin 3) ℂ := X 1 ^ 2 - X 0 * X 2
  let g2 : MvPolynomial (Fin 3) ℂ := X 0 ^ 3 - X 1 * X 2
  let g3 : MvPolynomial (Fin 3) ℂ := X 2 ^ 2 - X 0 ^ 2 * X 1
  have k1 : path g1 = 0 := by simp [g1, path]; ring
  have k2 : path g2 = 0 := by simp [g2, path]; ring
  have k3 : path g3 = 0 := by simp [g3, path]; ring
  have mon : ∀ (m : Fin 3 →₀ ℕ) (i j : Fin 3) (a b : ℕ),
      (X i ^ a * X j ^ b : MvPolynomial (Fin 3) ℂ).coeff m
        = if Finsupp.single i a + Finsupp.single j b = m then 1 else 0 := by
    intro m i j a b
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
    simp only [eq_comm]
  have cf : ∀ (m : Fin 3 →₀ ℕ) (i j : Fin 3) (a b : ℕ) (k l : Fin 3) (c d : ℕ),
      (X i ^ a * X j ^ b - X k ^ c * X l ^ d : MvPolynomial (Fin 3) ℂ).coeff m
        = (if Finsupp.single i a + Finsupp.single j b = m then 1 else 0)
          - (if Finsupp.single k c + Finsupp.single l d = m then 1 else 0) := by
    intro m i j a b k l c d
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, mon, mon]
  have v1 : threeCoeffs g1 = Pi.single 0 1 := by
    have e1 : g1 = X 1 ^ 2 * X 0 ^ 0 - X 0 ^ 1 * X 2 ^ 1 := by simp [g1]
    funext i
    fin_cases i <;>
      (dsimp [threeCoeffs]
       rw [e1, cf]
       simp [Finsupp.ext_iff, Fin.forall_fin_succ])
  have v2 : threeCoeffs g2 = Pi.single 1 1 := by
    have e1 : g2 = X 0 ^ 3 * X 1 ^ 0 - X 1 ^ 1 * X 2 ^ 1 := by simp [g2]
    funext i
    fin_cases i <;>
      (dsimp [threeCoeffs]
       rw [e1, cf]
       simp [Finsupp.ext_iff, Fin.forall_fin_succ])
  have v3 : threeCoeffs g3 = Pi.single 2 1 := by
    have e1 : g3 = X 2 ^ 2 * X 0 ^ 0 - X 0 ^ 2 * X 1 ^ 1 := by simp [g3]
    funext i
    fin_cases i <;>
      (dsimp [threeCoeffs]
       rw [e1, cf]
       simp [Finsupp.ext_iff, Fin.forall_fin_succ])
  have top : (⊤ : Submodule ℂ (Fin 3 → ℂ)) ≤
      Submodule.span ℂ (Set.range ![threeCoeffs f, threeCoeffs g]) := by
    rw [← (Pi.basisFun ℂ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    fin_cases i
    · exact v1 ▸ mem g1 k1
    · exact v2 ▸ mem g2 k2
    · exact v3 ▸ mem g3 k3
  have h1 := Submodule.finrank_mono top
  have h2 := finrank_range_le_card (R := ℂ) ![threeCoeffs f, threeCoeffs g]
  rw [finrank_top, Module.finrank_fin_fun] at h1
  rw [Set.finrank, Fintype.card_fin] at h2
  omega

end Three

/-! ## The last peg -/

section Pegs

abbrev Hole := ℤ × ℤ

/-- The 33 holes. -/
def board : Finset Hole :=
  ((Finset.Icc (-3 : ℤ) 3) ×ˢ (Finset.Icc (-3 : ℤ) 3)).filter
    (fun p => |p.1| ≤ 1 ∨ |p.2| ≤ 1)

theorem card_board : board.card = 33 := by decide

lemma mem_board (p : Hole) :
    p ∈ board ↔ |p.1| ≤ 3 ∧ |p.2| ≤ 3 ∧ (|p.1| ≤ 1 ∨ |p.2| ≤ 1) := by
  simp [board, abs_le, and_assoc]

def directions : Finset Hole := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- A jump: the peg on `p` jumps over the peg on `p + v` onto the empty hole `p + v + v`. -/
def Jump (s t : Finset Hole) : Prop :=
  ∃ p v : Hole, v ∈ directions ∧ p ∈ board ∧ p + v ∈ board ∧ p + v + v ∈ board ∧
    p ∈ s ∧ p + v ∈ s ∧ p + v + v ∉ s ∧
    t = insert (p + v + v) ((s.erase p).erase (p + v))

def start : Finset Hole := board.erase (0, 0)

/-- The powers of `w` in the field with four elements, as an additive group. -/
def pw (n : ℤ) : ZMod 2 × ZMod 2 :=
  if n % 3 = 0 then (1, 0) else if n % 3 = 1 then (0, 1) else (1, 1)

lemma pw_three (n a : ℤ) (ha : a = 1 ∨ a = -1) : pw n + pw (n + a) + pw (n + a + a) = 0 := by
  have h : ∀ m : ℤ, pw m = pw (m % 3) := fun m => by simp [pw]
  rw [h n, h (n + a), h (n + a + a)]
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases ha with rfl | rfl <;> rcases this with h0 | h0 | h0
  all_goals
    simp only [Int.add_emod n, Int.add_emod (n + _), h0]
    decide

lemma pw_eq_zero {n : ℤ} (h : pw n = pw 0) : n % 3 = 0 := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · exact h3
  · simp [pw, h3] at h
  · simp [pw, h3] at h

def total (ε : ℤ) (s : Finset Hole) : ZMod 2 × ZMod 2 := ∑ p ∈ s, pw (p.1 + ε * p.2)

lemma total_jump {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {s t : Finset Hole} (h : Jump s t) :
    total ε t = total ε s := by
  obtain ⟨p, v, hv, _, _, _, hp, hq, hr, rfl⟩ := h
  have hne : p + v ≠ p := by
    intro h
    have : v = 0 := by simpa using h
    subst this
    simp [directions, Prod.ext_iff] at hv
  set f : Hole → ZMod 2 × ZMod 2 := fun x => pw (x.1 + ε * x.2) with hf
  have h3 : f p + f (p + v) + f (p + v + v) = 0 := by
    have key : ∀ a : ℤ, a = v.1 + ε * v.2 → a = 1 ∨ a = -1 := by
      intro a ha
      simp only [directions, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> rcases hε with rfl | rfl <;> simp at ha <;> omega
    have e1 : (p + v).1 + ε * (p + v).2 = (p.1 + ε * p.2) + (v.1 + ε * v.2) := by
      simp [Prod.fst_add, Prod.snd_add]; ring
    have e2 : (p + v + v).1 + ε * (p + v + v).2
        = (p.1 + ε * p.2) + (v.1 + ε * v.2) + (v.1 + ε * v.2) := by
      simp [Prod.fst_add, Prod.snd_add]; ring
    simp only [hf, e1, e2]
    exact pw_three _ _ (key _ rfl)
  have hq' : p + v ∈ s.erase p := Finset.mem_erase.2 ⟨hne, hq⟩
  have hr' : p + v + v ∉ (s.erase p).erase (p + v) := fun h =>
    hr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have s1 := Finset.add_sum_erase s f hp
  have s2 := Finset.add_sum_erase _ f hq'
  change ∑ x ∈ insert (p + v + v) ((s.erase p).erase (p + v)), f x = ∑ x ∈ s, f x
  rw [Finset.sum_insert hr', ← s1, ← s2]
  have two : ∀ z : ZMod 2 × ZMod 2, z + z = 0 := by decide
  have h4 : f (p + v + v) = f p + f (p + v) := by
    calc f (p + v + v) = f (p + v + v) + (f p + f (p + v) + f (p + v + v)) := by rw [h3, add_zero]
      _ = (f p + f (p + v)) + (f (p + v + v) + f (p + v + v)) := by abel
      _ = f p + f (p + v) := by rw [two, add_zero]
  rw [h4]
  abel

lemma reach_invariant {s : Finset Hole} (h : Relation.ReflTransGen Jump start s) :
    s ⊆ board ∧ total 1 s = total 1 start ∧ total (-1) s = total (-1) start := by
  induction h with
  | refl => exact ⟨Finset.erase_subset _ _, rfl, rfl⟩
  | tail _ h ih =>
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨p, v, _, _, _, hb, _, _, _, rfl⟩ := h
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ih.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    · rw [total_jump (Or.inl rfl) h]; exact ih.2.1
    · rw [total_jump (Or.inr rfl) h]; exact ih.2.2

/-- last-peg -/
theorem lastPeg :
    (∀ q : Hole, Relation.ReflTransGen Jump start {q} →
      q ∈ ({(0, 0), (3, 0), (-3, 0), (0, 3), (0, -3)} : Finset Hole)) ∧
    (∀ q ∈ ({(3, 0), (-3, 0), (0, 3), (0, -3)} : Finset Hole),
      Relation.ReflTransGen Jump start {q} → Relation.ReflTransGen Jump start {(0, 0)}) := by
  constructor
  · intro q hq
    obtain ⟨hb, h1, h2⟩ := reach_invariant hq
    have s1 : total 1 start = pw 0 := by decide
    have s2 : total (-1) start = pw 0 := by decide
    have e1 := pw_eq_zero (n := q.1 + 1 * q.2) (by simpa only [total, Finset.sum_singleton] using h1.trans s1)
    have e2 := pw_eq_zero (n := q.1 + (-1) * q.2) (by simpa only [total, Finset.sum_singleton] using h2.trans s2)
    have fin : ∀ q ∈ board, (q.1 + 1 * q.2) % 3 = 0 → (q.1 + (-1) * q.2) % 3 = 0 →
        q ∈ ({(0, 0), (3, 0), (-3, 0), (0, 3), (0, -3)} : Finset Hole) := by decide
    exact fin q (hb (by simp)) e1 e2
  · intro q hq4 hq
    rcases hq.cases_tail with h | ⟨s, hs, hj⟩
    · have : ({q} : Finset Hole).card = start.card := by rw [h]
      have c : start.card = 32 := by decide
      rw [c, Finset.card_singleton] at this
      omega
    · obtain ⟨p, v, hv, hpb, hmb, htb, hp, hm, ht, he⟩ := hj
      have hq' : p + v + v = q := by
        have : p + v + v ∈ ({q} : Finset Hole) := by
          rw [he]; exact Finset.mem_insert_self _ _
        simpa using this
      have hsub : s = {p, p + v} := by
        ext x
        constructor
        · intro hx
          by_contra hc
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          have : x ∈ ({q} : Finset Hole) := by
            rw [he]
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.2 ⟨hc.2, Finset.mem_erase.2 ⟨hc.1, hx⟩⟩)
          rw [Finset.mem_singleton, ← hq'] at this
          exact ht (this ▸ hx)
        · intro hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hp
          · rw [Finset.mem_singleton] at hx; exact hx ▸ hm
      -- the other jump: `p + v` jumps over `p` onto `p - v`, which is the middle
      have hmid : ∀ v ∈ directions, ∀ q ∈ ({(3, 0), (-3, 0), (0, 3), (0, -3)} : Finset Hole),
          q - v - v ∈ board → q - v - v - v = 0 ∧ -v ∈ directions := by decide
      have hpq : q - v - v = p := by rw [← hq']; abel
      obtain ⟨h0, hnv⟩ := hmid v hv q hq4 (hpq ▸ hpb)
      rw [hpq] at h0
      have hpv : p = v := sub_eq_zero.1 h0
      subst hpv
      refine hs.tail ⟨p + p, -p, hnv, hmb, ?_, ?_, hm, ?_, ?_, ?_⟩
      all_goals try rw [hsub]
      all_goals
        simp only [directions, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide

end Pegs

end Arche.Lessons.Claims.KI3
