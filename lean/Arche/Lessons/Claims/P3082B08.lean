import Mathlib

/-!
Certificates for claims of the inquiry `elimination` (batch P3082B08).
-/

namespace Arche.Lessons.Claims.P3082B08

open Finset

/-- A positive number all of whose prime exponents are even is a square. -/
lemma isSquare_of_even_factorization {m : ℕ} (hm : m ≠ 0) (h : ∀ q, Even (m.factorization q)) :
    IsSquare m := by
  refine ⟨∏ q ∈ m.factorization.support, q ^ (m.factorization q / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_add]
  congr 1
  obtain ⟨t, ht⟩ := h q
  omega

/-- `squares-by-elimination`. -/
theorem squaresByElimination (n : ℕ) (_hn : 1 ≤ n) (p : Fin n → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) :
    (∀ L : List ℕ, n < L.length → (∀ a ∈ L, 0 < a) →
      (∀ a ∈ L, ∀ q : ℕ, q.Prime → q ∣ a → q ∈ Set.range p) →
      ∃ S : Finset (Fin L.length), S.Nonempty ∧ IsSquare (∏ i ∈ S, L.get i)) ∧
    (∃ L : List ℕ, L.length = n ∧ (∀ a ∈ L, 0 < a) ∧
      (∀ a ∈ L, ∀ q : ℕ, q.Prime → q ∣ a → q ∈ Set.range p) ∧
      ∀ S : Finset (Fin L.length), S.Nonempty → ¬ IsSquare (∏ i ∈ S, L.get i)) := by
  constructor
  · intro L hL hpos hprimes
    let v : Fin L.length → (Fin n → ZMod 2) := fun i j => ((L.get i).factorization (p j) : ZMod 2)
    have hdep : ¬ LinearIndependent (ZMod 2) v := by
      intro h
      have := h.fintype_card_le_finrank
      simp at this
      omega
    obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.1 hdep
    have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    set S := univ.filter (fun i => g i ≠ 0) with hS
    refine ⟨S, ⟨i0, by simp [hS, hi0]⟩, ?_⟩
    have hne : ∀ i ∈ S, L.get i ≠ 0 := fun i _ => (hpos _ (List.get_mem L i)).ne'
    have hprod : ∏ i ∈ S, L.get i ≠ 0 := Finset.prod_ne_zero_iff.2 hne
    refine isSquare_of_even_factorization hprod fun q => ?_
    by_cases hq : q ∈ Set.range p
    · obtain ⟨j, rfl⟩ := hq
      rw [← ZMod.natCast_eq_zero_iff_even, Nat.factorization_prod_apply hne, Nat.cast_sum]
      have := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← this, hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [h01 _ h, one_mul]
      · simp at h
        simp [h]
    · have : (∏ i ∈ S, L.get i).factorization q = 0 := by
        rw [Nat.factorization_prod_apply hne]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hqp : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hq (hprimes _ (List.get_mem L i) q hqp hd)
        · exact Nat.factorization_eq_zero_of_not_prime _ hqp
      rw [this]
      exact Even.zero
  · refine ⟨List.ofFn p, by simp, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
      exact (hp j).pos
    · intro a ha q hq hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
      exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hq (hp j)).1 hd).symm⟩
    · intro S hS hsq
      obtain ⟨i0, hi0⟩ := hS
      have hlen : (List.ofFn p).length = n := by simp
      have hget : ∀ i : Fin (List.ofFn p).length, (List.ofFn p).get i = p (Fin.cast hlen i) := by
        intro i; simp; rfl
      have hne : ∀ i ∈ S, (List.ofFn p).get i ≠ 0 := fun i _ => by
        rw [hget]; exact (hp _).ne_zero
      have hfac : (∏ i ∈ S, (List.ofFn p).get i).factorization (p (Fin.cast hlen i0)) = 1 := by
        rw [Nat.factorization_prod_apply hne, Finset.sum_eq_single i0]
        · rw [hget, (hp _).factorization_self]
        · intro i _ hi
          rw [hget, (hp _).factorization, Finsupp.single_eq_of_ne]
          intro h
          exact hi (Fin.cast_injective hlen (hinj h).symm)
        · exact fun h => absurd hi0 h
      obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact (Finset.prod_ne_zero_iff.2 hne) hr
      rw [hr, Nat.factorization_mul hr0 hr0, add_apply] at hfac
      omega

/-- `splitting-1649`. -/
theorem splitting1649 :
    (1649 : ℤ) ∣ 114 ^ 2 - 80 ^ 2 ∧ ¬ (1649 : ℤ) ∣ 114 - 80 ∧ ¬ (1649 : ℤ) ∣ 114 + 80 ∧
      1649 = 17 * 97 := by
  norm_num

/-- `useful-drop`: the proportion of vectors of `F_2^n` outside `U`. -/
theorem usefulDrop (n r : ℕ) (_h : r ≤ n) (U : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hU : Module.finrank (ZMod 2) U = r) :
    (Nat.card {v : Fin n → ZMod 2 // v ∉ U} : ℝ) / Nat.card (Fin n → ZMod 2)
      = 1 - (2 : ℝ) ^ ((r : ℤ) - n) := by
  classical
  have hUc : Fintype.card U = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hU]
  have hT : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  have hle : Fintype.card U ≤ Fintype.card (Fin n → ZMod 2) := Fintype.card_subtype_le _
  have hc : Fintype.card {v : Fin n → ZMod 2 // v ∉ U} = 2 ^ n - 2 ^ r := by
    rw [← hT, ← hUc]
    exact Fintype.card_subtype_compl (fun v => v ∈ U)
  rw [hUc, hT] at hle
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc, hT, Nat.cast_sub hle,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  push_cast
  field_simp

/-- The vectors orthogonal to a non-zero vector are half of all. -/
lemma card_dot_eq_zero {n : ℕ} (d : Fin n → ZMod 2) (hd : d ≠ 0) :
    Nat.card {v : Fin n → ZMod 2 // v ⬝ᵥ d = 0} = 2 ^ (n - 1) := by
  classical
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => v ⬝ᵥ d
      map_add' := fun a b => add_dotProduct a b d
      map_smul' := fun c a => smul_dotProduct c a d }
  have hf : f ≠ 0 := by
    intro h
    apply hd
    funext i
    have := LinearMap.congr_fun h (Pi.single i 1)
    simpa [f, single_dotProduct] using this
  have hk := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ZMod 2) (f := f) hf
  rw [Module.finrank_fin_fun] at hk
  have : Nat.card {v : Fin n → ZMod 2 // v ⬝ᵥ d = 0} = Nat.card (LinearMap.ker f) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun v => by simp [f])
  rw [this, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  congr 1
  omega

/-- `few-extra-drops`: the proportion of `(n+k)` by `n` matrices over `F_2` of rank `n`. -/
theorem fewExtraDrops (n k : ℕ) (hn : 1 ≤ n) :
    1 - (1 : ℝ) / 2 ^ k <
      (Nat.card {M : Matrix (Fin (n + k)) (Fin n) (ZMod 2) // M.rank = n} : ℝ) /
        Nat.card (Matrix (Fin (n + k)) (Fin n) (ZMod 2)) := by
  classical
  have hT : Fintype.card (Matrix (Fin (n + k)) (Fin n) (ZMod 2)) = 2 ^ (n * (n + k)) := by
    change Fintype.card (Fin (n + k) → Fin n → ZMod 2) = _
    simp [← pow_mul]
  set D : Finset (Fin n → ZMod 2) := univ.erase 0 with hD
  set bad : Finset (Matrix (Fin (n + k)) (Fin n) (ZMod 2)) :=
    univ.filter (fun M => ¬ M.rank = n) with hbad
  have hsub : bad ⊆ D.biUnion (fun d => univ.filter (fun M => M.mulVec d = 0)) := by
    intro M hM
    rw [hbad, mem_filter] at hM
    have hker : LinearMap.ker M.mulVecLin ≠ ⊥ := by
      intro h
      apply hM.2
      have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [h, finrank_bot, Module.finrank_fin_fun] at this
      rw [M.finrank_range_mulVecLin] at this
      simpa using this
    obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 hker
    rw [mem_biUnion]
    exact ⟨d, by simp [hD, hd0], by simpa using hd⟩
  have hone : ∀ d ∈ D, (univ.filter (fun M : Matrix (Fin (n + k)) (Fin n) (ZMod 2) =>
      M.mulVec d = 0)).card = 2 ^ ((n - 1) * (n + k)) := by
    intro d hd
    have hd0 : d ≠ 0 := (mem_erase.1 hd).1
    have e : {M : Matrix (Fin (n + k)) (Fin n) (ZMod 2) // M.mulVec d = 0} ≃
        (Fin (n + k) → {v : Fin n → ZMod 2 // v ⬝ᵥ d = 0}) :=
      { toFun := fun M i => ⟨M.1 i, congrFun M.2 i⟩
        invFun := fun f => ⟨Matrix.of fun i => (f i).1, funext fun i => (f i).2⟩
        left_inv := fun M => rfl
        right_inv := fun f => rfl }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun,
      card_dot_eq_zero d hd0, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
  have hDc : D.card = 2 ^ n - 1 := by
    rw [hD, card_erase_of_mem (mem_univ _), card_univ]
    simp
  have hbadc : bad.card ≤ (2 ^ n - 1) * 2 ^ ((n - 1) * (n + k)) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl hone, sum_const, hDc, smul_eq_mul]
  have hlt : bad.card * 2 ^ k < 2 ^ (n * (n + k)) := by
    have h1 : (2 ^ n - 1) * 2 ^ ((n - 1) * (n + k)) * 2 ^ k
        < 2 ^ n * 2 ^ ((n - 1) * (n + k)) * 2 ^ k := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      refine Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) ?_) ?_ <;>
        positivity
    have h2 : 2 ^ n * 2 ^ ((n - 1) * (n + k)) * 2 ^ k = 2 ^ (n * (n + k)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hbadc) (h2 ▸ h1)
  have hgood : Nat.card {M : Matrix (Fin (n + k)) (Fin n) (ZMod 2) // M.rank = n}
      + bad.card = 2 ^ (n * (n + k)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hT, hbad]
    exact card_filter_add_card_filter_not _
  rw [Nat.card_eq_fintype_card (α := Matrix (Fin (n + k)) (Fin n) (ZMod 2)), hT]
  set g := Nat.card {M : Matrix (Fin (n + k)) (Fin n) (ZMod 2) // M.rank = n}
  have hg' : (g : ℝ) + bad.card = 2 ^ (n * (n + k)) := by exact_mod_cast hgood
  have hlt' : (bad.card : ℝ) * 2 ^ k < 2 ^ (n * (n + k)) := by exact_mod_cast hlt
  push_cast
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hN : (0 : ℝ) < 2 ^ (n * (n + k)) := by positivity
  rw [lt_div_iff₀ hN, sub_mul, one_div_mul_eq_div]
  have : (bad.card : ℝ) < 2 ^ (n * (n + k)) / 2 ^ k := (lt_div_iff₀ hk).2 hlt'
  linarith

/-- The product `(1 - 1/2)(1 - 1/4)...(1 - 1/2^n)`. -/
noncomputable def P (n : ℕ) : ℝ := ∏ i ∈ Icc 1 n, (1 - 1 / 2 ^ i)

lemma P_succ (n : ℕ) : P (n + 1) = P n * (1 - 1 / 2 ^ (n + 1)) := by
  unfold P
  rw [prod_Icc_succ_top (by omega)]

lemma factor_pos (i : ℕ) : (0 : ℝ) < 1 - 1 / 2 ^ (i + 1) := by
  have h : (1 : ℝ) < 2 ^ (i + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have : (1 : ℝ) / 2 ^ (i + 1) < 1 := (div_lt_one (by positivity)).2 h
  linarith

lemma P_pos (n : ℕ) : 0 < P n := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P_succ]; exact mul_pos ih (factor_pos n)

lemma P_strictAnti : StrictAnti P := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  rw [P_succ]
  have h : (0 : ℝ) < 1 / 2 ^ (n + 1) := by positivity
  nlinarith [P_pos n]

lemma P_lower (N m : ℕ) : P N * (1 - (1 / 2 ^ N - 1 / 2 ^ (N + m))) ≤ P (N + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, P_succ]
    have hf := factor_pos (N + m)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hf.le)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (P_pos N).le
    have e : (1 : ℝ) / 2 ^ (N + m) = 2 * (1 / 2 ^ (N + m + 1)) := by
      rw [pow_succ]; field_simp
    have h0 : (0 : ℝ) ≤ 1 / 2 ^ (N + m + 1) := by positivity
    have h1 : (1 : ℝ) / 2 ^ (N + m) ≤ 1 / 2 ^ N :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [e] at h1 ⊢
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

lemma P_eq_reflect (n : ℕ) : P n = ∏ i : Fin n, (1 - (2 : ℝ) ^ (i : ℕ) / 2 ^ n) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - (2 : ℝ) ^ i / 2 ^ n)]
  unfold P
  rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1
  omega

/-- `square-system-modulo-two`. -/
theorem squareSystemModuloTwo :
    (∀ n : ℕ, 1 ≤ n →
      (Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // IsUnit M} : ℝ) /
        Nat.card (Matrix (Fin n) (Fin n) (ZMod 2)) = ∏ i ∈ Icc 1 n, (1 - 1 / (2 : ℝ) ^ i)) ∧
    StrictAnti (fun n : ℕ => ∏ i ∈ Icc 1 n, (1 - 1 / (2 : ℝ) ^ i)) ∧
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => ∏ i ∈ Icc 1 n, (1 - 1 / (2 : ℝ) ^ i))
        Filter.atTop (nhds L) ∧ 0.2887 < L ∧ L < 0.2889 := by
  refine ⟨fun n _ => ?_, P_strictAnti, ?_⟩
  · have h1 : Nat.card {M : Matrix (Fin n) (Fin n) (ZMod 2) // IsUnit M}
        = Nat.card (GL (Fin n) (ZMod 2)) :=
      Nat.card_congr
        { toFun := fun M => M.2.unit
          invFun := fun u => ⟨u.1, u.isUnit⟩
          left_inv := fun M => by simp
          right_inv := fun u => by ext1; simp }
    have h2 : Nat.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
      change Nat.card (Fin n → Fin n → ZMod 2) = _
      simp [← pow_mul]
    rw [h1, h2, Matrix.card_GL_field]
    change _ = P n
    rw [P_eq_reflect, ZMod.card, Nat.cast_prod, pow_mul]
    push_cast
    have : ((2 : ℝ) ^ n) ^ n = ∏ _i : Fin n, (2 : ℝ) ^ n := by simp
    rw [this, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hi : (2 : ℕ) ^ (i : ℕ) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) i.2.le
    rw [Nat.cast_sub hi]
    push_cast
    field_simp
  · have hbdd : BddBelow (Set.range P) := ⟨0, by
      rintro _ ⟨n, rfl⟩; exact (P_pos n).le⟩
    have ht := tendsto_atTop_ciInf P_strictAnti.antitone hbdd
    refine ⟨_, ht, ?_, ?_⟩
    · have hN : (0.2887 : ℝ) < P 14 * (1 - 1 / 2 ^ 14) := by
        unfold P
        norm_num [prod_Icc_succ_top]
      refine lt_of_lt_of_le hN (le_ciInf fun n => ?_)
      have key : ∀ m, P 14 * (1 - 1 / 2 ^ 14) ≤ P (14 + m) := by
        intro m
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (P_pos 14).le) (P_lower 14 m)
        have : (0 : ℝ) ≤ 1 / 2 ^ (14 + m) := by positivity
        linarith
      rcases le_total n 14 with h | h
      · exact (key 0).trans (P_strictAnti.antitone h)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        exact key m
    · have hN : P 14 < 0.2889 := by
        unfold P
        norm_num [prod_Icc_succ_top]
      exact lt_of_le_of_lt (ciInf_le hbdd 14) hN

/-- `chords`. The order of removal is an injective `f : V → ℕ`. As long as no new edge has arisen,
the graph at the removal of `x` is `G` on the vertices not yet removed, so "no new edge arises"
says that any two later neighbours of `x` are already adjacent in `G`. -/
theorem chords {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → ℕ) (hf : Function.Injective f)
    (hno : ∀ x y z : V, f x < f y → f x < f z → G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z)
    (v : V) (c : G.Walk v v) (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    ∃ a ∈ c.support, ∃ b ∈ c.support, G.Adj a b ∧ s(a, b) ∉ c.edges := by
  classical
  obtain ⟨x, hx, hmin⟩ := c.support.toFinset.exists_min_image f
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hx
  set d := c.rotate x hx with hd
  have hdc : d.IsCycle := hc.rotate hx
  have hdl : d.length = c.length := SimpleGraph.Walk.length_rotate _ _ _
  have hsup : ∀ w, w ∈ d.support ↔ w ∈ c.support := fun w => by
    rw [hd]; exact SimpleGraph.Walk.mem_support_rotate_iff ..
  have hedge : ∀ e, e ∈ d.edges ↔ e ∈ c.edges := fun e => by
    rw [hd]; exact (SimpleGraph.Walk.rotate_edges c x hx).mem_iff
  set L := d.length with hL
  have hL4 : 4 ≤ L := by omega
  have hinj := hdc.getVert_injOn
  set y := d.getVert 1 with hy
  set z := d.getVert (L - 1) with hz
  have hxy : G.Adj x y := by
    have := d.adj_getVert_succ (i := 0) (by omega)
    simpa using this
  have hxz : G.Adj x z := by
    have := d.adj_getVert_succ (i := L - 1) (by omega)
    rw [show L - 1 + 1 = L by omega, hL, SimpleGraph.Walk.getVert_length] at this
    exact this.symm
  have hys : y ∈ c.support := (hsup _).1 (d.getVert_mem_support _)
  have hzs : z ∈ c.support := (hsup _).1 (d.getVert_mem_support _)
  have hfy : f x < f y :=
    lt_of_le_of_ne (hmin _ (List.mem_toFinset.2 hys)) fun h => hxy.ne (hf h)
  have hfz : f x < f z :=
    lt_of_le_of_ne (hmin _ (List.mem_toFinset.2 hzs)) fun h => hxz.ne (hf h)
  have hyz : y ≠ z := by
    intro h
    have := hinj (show 1 ∈ Set.Ioc 0 d.length from ⟨by omega, by omega⟩)
      (show L - 1 ∈ Set.Ioc 0 d.length from ⟨by omega, by omega⟩) h
    omega
  refine ⟨y, hys, z, hzs, hno x y z hfy hfz hxy hxz hyz, fun hmem => ?_⟩
  rw [← hedge, List.mem_iff_getElem] at hmem
  obtain ⟨i, hi, he⟩ := hmem
  rw [SimpleGraph.Walk.length_edges] at hi
  have he' : s(d.getVert i, d.getVert (i + 1)) = s(y, z) := by
    rw [← he, SimpleGraph.Walk.getElem_edges]
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [SimpleGraph.Walk.getVert_zero] at he'
    rcases Sym2.eq_iff.1 he' with ⟨h, _⟩ | ⟨h, _⟩
    · exact hxy.ne h
    · exact hxz.ne h
  have hi1 : i ∈ Set.Ioc 0 d.length := ⟨by omega, by omega⟩
  have hi2 : i + 1 ∈ Set.Ioc 0 d.length := ⟨by omega, by omega⟩
  rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := hinj hi1 (show 1 ∈ Set.Ioc 0 d.length from ⟨by omega, by omega⟩) h1
    have b := hinj hi2 (show L - 1 ∈ Set.Ioc 0 d.length from ⟨by omega, by omega⟩) h2
    omega
  · have a := hinj hi1 (show L - 1 ∈ Set.Ioc 0 d.length from ⟨by omega, by omega⟩) h1
    have b := hinj hi2 (show 1 ∈ Set.Ioc 0 d.length from ⟨by omega, by omega⟩) h2
    omega

/-- Between finitely many lower and upper bounds with each lower at most each upper there is
a number. -/
lemma exists_between_finite {α β : Type*} [Finite α] [Finite β] (l : α → ℝ) (u : β → ℝ)
    (h : ∀ a b, l a ≤ u b) : ∃ y, (∀ a, l a ≤ y) ∧ ∀ b, y ≤ u b := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rcases isEmpty_or_nonempty α with hα | hα
  · rcases isEmpty_or_nonempty β with hβ | hβ
    · exact ⟨0, fun a => (IsEmpty.false a).elim, fun b => (IsEmpty.false b).elim⟩
    · obtain ⟨b, hb⟩ := Finite.exists_min u
      exact ⟨u b, fun a => (IsEmpty.false a).elim, hb⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max l
    exact ⟨l a, ha, h a⟩

/-- One step of Fourier–Motzkin elimination, with the new inequalities written as
non-negative combinations of the old ones. -/
lemma elimination_step {I : Type} [Fintype I] {n : ℕ} (a : I → Fin (n + 1) → ℝ) (b : I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → I → ℝ), (∀ j i, 0 ≤ w j i) ∧
      (∀ j, ∑ i, w j i * a i (Fin.last n) = 0) ∧
      ∀ x : Fin n → ℝ, (∃ y : ℝ, ∀ i, a i ⬝ᵥ Fin.snoc x y ≤ b i) ↔
        ∀ j, ∑ i, w j i * (∑ k, a i k.castSucc * x k) ≤ ∑ i, w j i * b i := by
  classical
  set c : I → ℝ := fun i => a i (Fin.last n) with hc
  let w : {i // c i = 0} ⊕ ({i // 0 < c i} × {i // c i < 0}) → I → ℝ :=
    Sum.elim (fun z => Pi.single z.1 1)
      (fun pq => Pi.single pq.1.1 (c pq.1.1)⁻¹ + Pi.single pq.2.1 (-c pq.2.1)⁻¹)
  have hsum : ∀ (i0 : I) (t : ℝ) (g : I → ℝ), ∑ i, (Pi.single i0 t : I → ℝ) i * g i = t * g i0 := by
    intro i0 t g
    exact single_dotProduct g t i0
  have hsum2 : ∀ (p q : I) (s t : ℝ) (g : I → ℝ),
      ∑ i, (Pi.single p s + Pi.single q t : I → ℝ) i * g i = s * g p + t * g q := by
    intro p q s t g
    simp only [Pi.add_apply, add_mul, sum_add_distrib, hsum]
  refine ⟨_, inferInstance, w, ?_, ?_, ?_⟩
  · rintro (z | ⟨p, q⟩) i
    · simp only [w, Sum.elim_inl, Pi.single_apply]
      split_ifs <;> norm_num
    · have hp : (0 : ℝ) ≤ (c p.1)⁻¹ := inv_nonneg.2 p.2.le
      have hq : (0 : ℝ) ≤ (-c q.1)⁻¹ := inv_nonneg.2 (by linarith [q.2])
      simp only [w, Sum.elim_inr, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
  · rintro (z | ⟨p, q⟩)
    · change ∑ i, (Pi.single z.1 1 : I → ℝ) i * c i = 0
      rw [hsum, z.2, mul_zero]
    · change ∑ i, (Pi.single p.1 (c p.1)⁻¹ + Pi.single q.1 (-c q.1)⁻¹ : I → ℝ) i * c i = 0
      rw [hsum2, inv_mul_cancel₀ p.2.ne', inv_neg, neg_mul, inv_mul_cancel₀ q.2.ne]
      ring
  · intro x
    set r : I → ℝ := fun i => b i - ∑ k, a i k.castSucc * x k with hr
    have hdot : ∀ y i, (a i ⬝ᵥ Fin.snoc x y ≤ b i) ↔ c i * y ≤ r i := by
      intro y i
      have : a i ⬝ᵥ Fin.snoc x y = (∑ k, a i k.castSucc * x k) + c i * y := by
        simp [dotProduct, Fin.sum_univ_castSucc, hc]
      rw [this, hr]
      constructor <;> intro h <;> simp only at h ⊢ <;> linarith
    have hj : ∀ j, (∑ i, w j i * (∑ k, a i k.castSucc * x k) ≤ ∑ i, w j i * b i) ↔
        0 ≤ ∑ i, w j i * r i := by
      intro j
      simp only [hr, mul_sub, sum_sub_distrib, sub_nonneg]
    simp only [hdot, hj]
    have hz : ∀ z : {i // c i = 0}, ∑ i, w (.inl z) i * r i = r z.1 := by
      intro z
      change ∑ i, (Pi.single z.1 1 : I → ℝ) i * r i = _
      rw [hsum, one_mul]
    have hpq : ∀ (p : {i // 0 < c i}) (q : {i // c i < 0}),
        ∑ i, w (.inr (p, q)) i * r i = r p.1 / c p.1 - r q.1 / c q.1 := by
      intro p q
      change ∑ i, (Pi.single p.1 (c p.1)⁻¹ + Pi.single q.1 (-c q.1)⁻¹ : I → ℝ) i * r i = _
      rw [hsum2, inv_neg, div_eq_inv_mul, div_eq_inv_mul]
      ring
    have hup : ∀ y (p : {i // 0 < c i}), c p.1 * y ≤ r p.1 ↔ y ≤ r p.1 / c p.1 := by
      intro y p
      rw [le_div_iff₀ p.2, mul_comm]
    have hlo : ∀ y (q : {i // c i < 0}), c q.1 * y ≤ r q.1 ↔ r q.1 / c q.1 ≤ y := by
      intro y q
      rw [div_le_iff_of_neg q.2, mul_comm]
    constructor
    · rintro ⟨y, hy⟩ (z | ⟨p, q⟩)
      · rw [hz]
        have := hy z.1
        rwa [z.2, zero_mul] at this
      · rw [hpq, sub_nonneg]
        exact ((hlo y q).1 (hy _)).trans ((hup y p).1 (hy _))
    · intro h
      obtain ⟨y, hl, hu⟩ := exists_between_finite
        (fun q : {i // c i < 0} => r q.1 / c q.1) (fun p : {i // 0 < c i} => r p.1 / c p.1)
        (fun q p => by
          have := h (.inr (p, q))
          rwa [hpq, sub_nonneg] at this)
      refine ⟨y, fun i => ?_⟩
      rcases lt_trichotomy (c i) 0 with hi | hi | hi
      · exact (hlo y ⟨i, hi⟩).2 (hl ⟨i, hi⟩)
      · have := h (.inl ⟨i, hi⟩)
        rw [hz] at this
        rwa [hi, zero_mul]
      · exact (hup y ⟨i, hi⟩).2 (hu ⟨i, hi⟩)

/-- `shadow-of-inequalities`, with `n = m + 1`. -/
theorem shadowOfInequalities (m : ℕ) {I : Type} [Fintype I] (a : I → Fin (m + 1) → ℝ)
    (b : I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (a' : J → Fin m → ℝ) (b' : J → ℝ),
      Fin.init '' {z : Fin (m + 1) → ℝ | ∀ i, a i ⬝ᵥ z ≤ b i}
        = {x : Fin m → ℝ | ∀ j, a' j ⬝ᵥ x ≤ b' j} := by
  obtain ⟨J, hJ, w, _, _, h⟩ := elimination_step a b
  refine ⟨J, hJ, fun j k => ∑ i, w j i * a i k.castSucc, fun j => ∑ i, w j i * b i, ?_⟩
  have hsw : ∀ (j : J) (x : Fin m → ℝ), (fun k => ∑ i, w j i * a i k.castSucc) ⬝ᵥ x
      = ∑ i, w j i * (∑ k, a i k.castSucc * x k) := by
    intro j x
    simp only [dotProduct, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, hsw]
  rw [← h x]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z (Fin.last m), by simpa [Fin.snoc_init_self] using hz⟩
  · rintro ⟨y, hy⟩
    exact ⟨Fin.snoc x y, hy, by simp⟩

/-- `contradiction-in-a-sum`. -/
theorem contradictionInASum (n : ℕ) {I : Type} [Fintype I] (a : I → Fin n → ℝ) (b : I → ℝ)
    (h : ¬ ∃ x : Fin n → ℝ, ∀ i, a i ⬝ᵥ x ≤ b i) :
    ∃ lam : I → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i • a i = 0 ∧ ∑ i, lam i * b i = -1 := by
  classical
  induction n generalizing I with
  | zero =>
    have : ∃ i, b i < 0 := by
      by_contra hb
      push Not at hb
      exact h ⟨0, fun i => by simpa using hb i⟩
    obtain ⟨i0, hi0⟩ := this
    refine ⟨Pi.single i0 (-b i0)⁻¹, fun i => ?_, funext fun k => k.elim0, ?_⟩
    · rw [Pi.single_apply]
      split_ifs
      · exact inv_nonneg.2 (by linarith)
      · exact le_rfl
    · have : ∑ i, (Pi.single i0 (-b i0)⁻¹ : I → ℝ) i * b i = (-b i0)⁻¹ * b i0 :=
        single_dotProduct b _ i0
      rw [this, inv_neg, neg_mul, inv_mul_cancel₀ hi0.ne]
  | succ n ih =>
    obtain ⟨J, hJ, w, hw, hlast, hiff⟩ := elimination_step a b
    have hsw : ∀ (j : J) (x : Fin n → ℝ), (fun k => ∑ i, w j i * a i k.castSucc) ⬝ᵥ x
        = ∑ i, w j i * (∑ k, a i k.castSucc * x k) := by
      intro j x
      simp only [dotProduct, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    obtain ⟨mu, hmu, hmua, hmub⟩ := ih (I := J) (fun j k => ∑ i, w j i * a i k.castSucc)
      (fun j => ∑ i, w j i * b i) (by
        rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := (hiff x).2 fun j => hsw j x ▸ hx j
        exact h ⟨_, hy⟩)
    have hsw2 : ∀ g : I → ℝ, ∑ i, (∑ j, mu j * w j i) * g i = ∑ j, mu j * ∑ i, w j i * g i := by
      intro g
      simp only [sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    refine ⟨fun i => ∑ j, mu j * w j i,
      fun i => sum_nonneg fun j _ => mul_nonneg (hmu j) (hw j i), ?_, ?_⟩
    · funext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hsw2 (fun i => a i k)]
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · simp [hlast]
      · have := congrFun hmua k'
        rwa [Finset.sum_apply] at this
    · rw [hsw2]
      exact hmub

end Arche.Lessons.Claims.P3082B08
