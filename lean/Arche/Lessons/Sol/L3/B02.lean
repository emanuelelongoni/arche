import Mathlib

/-!
Certificates for worked solutions of exercises on group actions and Cauchy's theorem.
-/

namespace Arche.Lessons.Sol.L3.B02

open scoped Pointwise

/-! ### Actions, exercise 13 -/

section Subsets

variable (G X : Type*) [Group G] [MulAction G X] [DecidableEq X]

/-- The action of `G` on the `k`-element subsets of `X`, by `g • A = {g • a | a ∈ A}`. -/
@[reducible] def subsetAction (k : ℕ) : MulAction G {A : Finset X // A.card = k} where
  smul g A := ⟨A.1.image (g • ·), by
    rw [Finset.card_image_of_injective _ (MulAction.injective g), A.2]⟩
  one_smul A := by
    apply Subtype.ext
    show A.1.image ((1 : G) • ·) = A.1
    simp
  mul_smul g h A := by
    apply Subtype.ext
    show A.1.image ((g * h) • ·) = (A.1.image (h • ·)).image (g • ·)
    rw [Finset.image_image]
    congr 1
    funext x
    exact mul_smul g h x

/-- x.grp.actions.actions.13.solution -/
theorem actions13 [Fintype X] (n : ℕ) (hn : Fintype.card X = n) (h2 : 2 ≤ n) :
    (∀ k ≤ n, ∃ act : MulAction G {A : Finset X // A.card = k},
      ∀ (g : G) (A : {A : Finset X // A.card = k}),
        (act.toSMul.smul g A).1 = A.1.image (g • ·)) ∧
    (∀ k, 1 ≤ k → k ≤ n - 1 →
      letI := subsetAction G X k
      (MulAction.toPermHom G {A : Finset X // A.card = k}).ker =
        (MulAction.toPermHom G X).ker) ∧
    (∀ k, k = 0 ∨ k = n →
      letI := subsetAction G X k
      (MulAction.toPermHom G {A : Finset X // A.card = k}).ker = ⊤) := by
  refine ⟨fun k _ => ⟨subsetAction G X k, fun g A => rfl⟩, fun k hk1 hk2 => ?_, fun k hk => ?_⟩
  · let := subsetAction G X k
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      have hfix : ∀ A : Finset X, A.card = k → A.image (g • ·) = A := by
        intro A hA
        have := congrArg (fun σ : Equiv.Perm {A : Finset X // A.card = k} => (σ ⟨A, hA⟩).1) hg
        exact this
      apply Equiv.ext
      intro x
      show g • x = x
      by_contra hne
      have hcard : k - 1 ≤ ((Finset.univ.erase x).erase (g • x)).card := by
        rw [Finset.card_erase_of_mem (by simp [hne]), Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, hn]
        omega
      obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq hcard
      have hxB : x ∉ B := fun h => by
        have := hB h
        simp at this
      have hA : (insert x B).card = k := by
        rw [Finset.card_insert_of_notMem hxB, hBc]; omega
      have hmem : g • x ∈ (insert x B).image (g • ·) :=
        Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
      rw [hfix _ hA, Finset.mem_insert] at hmem
      rcases hmem with h | h
      · exact hne h
      · have := hB h
        simp at this
    · intro hg
      have hx : ∀ x : X, g • x = x := fun x =>
        congrArg (fun σ : Equiv.Perm X => σ x) hg
      apply Equiv.ext
      intro A
      apply Subtype.ext
      show A.1.image (g • ·) = A.1
      simp [hx]
  · let := subsetAction G X k
    rw [eq_top_iff]
    intro g _
    rw [MonoidHom.mem_ker]
    apply Equiv.ext
    intro A
    apply Subtype.ext
    show A.1.image (g • ·) = A.1
    rcases hk with rfl | rfl
    · rw [Finset.card_eq_zero.mp A.2, Finset.image_empty]
    · have hA : A.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [A.2, hn])
      rw [hA]
      exact Finset.image_univ_of_surjective (MulAction.surjective g)

end Subsets

/-! ### Actions, exercise 14 -/

/-- `C_n` acts faithfully on `k` points. -/
def Faithful (n k : ℕ) : Prop :=
  ∃ φ : Multiplicative (ZMod n) →* Equiv.Perm (Fin k), Function.Injective φ

/-- The sum of the prime powers in the factorisation of `n`. -/
def ppSum (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p ^ n.factorization p

lemma two_le_pp {n p : ℕ} (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h := Nat.mem_primeFactors.mp hp
  have h1 : 0 < n.factorization p := h.1.factorization_pos_of_dvd h.2.2 h.2.1
  calc 2 ≤ p := h.1.two_le
    _ ≤ p ^ n.factorization p := Nat.le_self_pow h1.ne' p

lemma pp_coprime {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hne)

lemma prod_pp {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rfl

lemma sum_le_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ i ∈ s, 2 ≤ f i) :
    ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have iha := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have : 2 ≤ ∏ i ∈ s, f i :=
        (h b (Finset.mem_insert_of_mem hb)).trans
          (Finset.single_le_prod (fun i hi => le_trans (by norm_num)
            (h i (Finset.mem_insert_of_mem hi))) hb)
      nlinarith

lemma faithful_ppSum {n : ℕ} (hn : n ≠ 0) : Faithful n (ppSum n) := by
  classical
  let Y := Σ p : n.primeFactors, ZMod ((p : ℕ) ^ n.factorization p)
  have hne : ∀ p : n.primeFactors, NeZero ((p : ℕ) ^ n.factorization p) := fun p =>
    ⟨by have := two_le_pp p.2; omega⟩
  have hdvd : ∀ p : n.primeFactors, (p : ℕ) ^ n.factorization p ∣ n := fun p => Nat.ordProj_dvd _ _
  have hcard : Fintype.card Y = ppSum n := by
    rw [Fintype.card_sigma]
    simp only [ZMod.card]
    exact Finset.sum_coe_sort n.primeFactors (fun p => p ^ n.factorization p)
  let c : ∀ p : n.primeFactors, ZMod n →+* ZMod ((p : ℕ) ^ n.factorization p) :=
    fun p => ZMod.castHom (hdvd p) _
  let ψ : Multiplicative (ZMod n) →* Equiv.Perm Y :=
    { toFun := fun a => Equiv.sigmaCongrRight fun p => Equiv.addRight (c p a.toAdd)
      map_one' := by
        apply Equiv.ext
        rintro ⟨p, x⟩
        show (⟨p, x + c p 0⟩ : Y) = ⟨p, x⟩
        rw [map_zero, add_zero]
      map_mul' := by
        intro a b
        apply Equiv.ext
        rintro ⟨p, x⟩
        show (⟨p, x + c p (a.toAdd + b.toAdd)⟩ : Y) = ⟨p, x + c p b.toAdd + c p a.toAdd⟩
        rw [map_add, add_comm (c p a.toAdd), add_assoc] }
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro a ha
    have key : ∀ p : n.primeFactors, (p : ℕ) ^ n.factorization p ∣ a.toAdd.val := by
      intro p
      have h1 := congrArg (fun σ : Equiv.Perm Y => σ ⟨p, 0⟩) ha
      have h2 : (⟨p, 0 + c p a.toAdd⟩ : Y) = ⟨p, 0⟩ := h1
      rw [zero_add] at h2
      have h3 : c p a.toAdd = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      haveI : NeZero n := ⟨hn⟩
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← ZMod.natCast_zmod_val a.toAdd, map_natCast] at h3
      exact h3
    have hdv : n ∣ a.toAdd.val := by
      have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p ∣ a.toAdd.val := by
        refine Finset.prod_dvd_of_isRelPrime ?_ (fun p hp => key ⟨p, hp⟩)
        intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp (pp_coprime hp hq hpq)
      rwa [prod_pp hn] at hprod
    haveI : NeZero n := ⟨hn⟩
    have h0 : a.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdv (ZMod.val_lt _)
    have : a.toAdd = 0 := (ZMod.val_eq_zero _).mp h0
    exact toAdd_eq_zero.mp this
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨(e.permCongrHom.toMonoidHom).comp ψ, e.permCongrHom.injective.comp hψ⟩

lemma prime_pow_dvd_lcm (s : Multiset ℕ) (h0 : ∀ x ∈ s, x ≠ 0) (p a : ℕ) (hp : p.Prime)
    (ha : a ≠ 0) (h : p ^ a ∣ s.lcm) : ∃ x ∈ s, p ^ a ∣ x := by
  induction s using Multiset.induction with
  | empty =>
    rw [Multiset.lcm_zero, Nat.dvd_one] at h
    exact absurd h (Nat.one_lt_pow ha hp.one_lt).ne'
  | cons x t ih =>
    have hx : x ≠ 0 := h0 x (Multiset.mem_cons_self _ _)
    have ht : t.lcm ≠ 0 := by
      rw [Ne, Multiset.lcm_eq_zero_iff]
      exact fun hm => h0 0 (Multiset.mem_cons_of_mem hm) rfl
    rw [Multiset.lcm_cons] at h
    change p ^ a ∣ Nat.lcm x t.lcm at h
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx ht), Nat.factorization_lcm hx ht,
      Finsupp.sup_apply] at h
    rcases le_sup_iff.mp h with h | h
    · exact ⟨x, Multiset.mem_cons_self _ _, (hp.pow_dvd_iff_le_factorization hx).mpr h⟩
    · obtain ⟨y, hy, hd⟩ := ih (fun y hy => h0 y (Multiset.mem_cons_of_mem hy))
        ((hp.pow_dvd_iff_le_factorization ht).mpr h)
      exact ⟨y, Multiset.mem_cons_of_mem hy, hd⟩

lemma ppSum_le_of_faithful {n k : ℕ} (hn : n ≠ 0) (h : Faithful n k) : ppSum n ≤ k := by
  classical
  obtain ⟨φ, hφ⟩ := h
  set σ := φ (Multiplicative.ofAdd (1 : ZMod n)) with hσ
  have hord : orderOf σ = n := by
    rw [hσ, orderOf_injective φ hφ, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hlcm : σ.cycleType.lcm = n := by rw [Equiv.Perm.lcm_cycleType, hord]
  have hsum : σ.cycleType.sum ≤ k := by
    rw [Equiv.Perm.sum_cycleType]
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ x ∈ σ.cycleType, x ≠ 0 := fun x hx => by
    have := Equiv.Perm.two_le_of_mem_cycleType hx; omega
  have hex : ∀ p ∈ n.primeFactors, ∃ x ∈ σ.cycleType, p ^ n.factorization p ∣ x := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    refine prime_pow_dvd_lcm _ h0 p _ h.1 (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne' ?_
    rw [hlcm]; exact Nat.ordProj_dvd _ _
  choose! f hf hfd using hex
  refine le_trans ?_ hsum
  have hmaps : ∀ p ∈ n.primeFactors, f p ∈ σ.cycleType.toFinset := fun p hp =>
    Multiset.mem_toFinset.mpr (hf p hp)
  unfold ppSum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hle : ∀ x ∈ σ.cycleType.toFinset,
      ∑ p ∈ n.primeFactors with f p = x, p ^ n.factorization p ≤ x := by
    intro x hx
    have hx0 := h0 x (Multiset.mem_toFinset.mp hx)
    refine le_trans (sum_le_prod _ _ fun p hp => two_le_pp (Finset.mem_filter.mp hp).1) ?_
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Finset.prod_dvd_of_isRelPrime ?_ ?_)
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (pp_coprime (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact hp2 ▸ hfd p hp1
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_multiset_count]
  refine Finset.sum_le_sum fun x hx => ?_
  have : 0 < σ.cycleType.count x := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_left x this

lemma isLeast_ppSum {n : ℕ} (hn : n ≠ 0) : IsLeast {k | Faithful n k} (ppSum n) :=
  ⟨faithful_ppSum hn, fun _ hk => ppSum_le_of_faithful hn hk⟩

lemma ppSum_eq_iff {n : ℕ} (hn : 2 ≤ n) : ppSum n = n ↔ IsPrimePow n := by
  have hn0 : n ≠ 0 := by omega
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  constructor
  · intro h
    by_contra hc
    have hpos : 0 < n.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    set t := n.primeFactors.erase a with ht
    have htne : t.Nonempty := by
      rw [← Finset.card_pos, ht, Finset.card_erase_of_mem ha]; omega
    have hins : insert a t = n.primeFactors := Finset.insert_erase ha
    have hat : a ∉ t := Finset.notMem_erase _ _
    have h2a := two_le_pp ha
    have h2t : ∀ i ∈ t, 2 ≤ i ^ n.factorization i := fun i hi =>
      two_le_pp (Finset.mem_of_mem_erase hi)
    have hle := sum_le_prod t (fun i => i ^ n.factorization i) h2t
    have hcop : Nat.Coprime (a ^ n.factorization a) (∏ i ∈ t, i ^ n.factorization i) :=
      Nat.Coprime.prod_right fun i hi =>
        pp_coprime ha (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm
    obtain ⟨b, hb⟩ := htne
    have h2P : 2 ≤ ∏ i ∈ t, i ^ n.factorization i :=
      (h2t b hb).trans (Finset.single_le_prod (f := fun i => i ^ n.factorization i)
        (fun i hi => le_trans (by norm_num) (h2t i hi)) hb)
    have h1 := prod_pp hn0
    unfold ppSum at h
    rw [← hins, Finset.sum_insert hat] at h
    rw [← hins, Finset.prod_insert hat] at h1
    set A := a ^ n.factorization a
    set P := ∏ i ∈ t, i ^ n.factorization i
    have hAP : A ≠ P := by
      intro e
      rw [← e, Nat.coprime_self] at hcop
      omega
    have : A + P < A * P := by
      rcases Nat.lt_or_gt_of_ne hAP with hl | hl <;> nlinarith
    omega
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have h1 := prod_pp hn0
    unfold ppSum
    rw [hp] at h1 ⊢
    simpa using h1

lemma ppSum_primePow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) : ppSum (p ^ a) = p ^ a := by
  unfold ppSum
  rw [Nat.primeFactors_prime_pow ha hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

lemma ppSum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b) :
    ppSum (a * b) = ppSum a + ppSum b := by
  unfold ppSum
  rw [h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul_of_coprime h, add_apply,
      Nat.factorization_eq_zero_of_not_dvd (n := b), add_zero]
    intro hd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (h ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul_of_coprime h, add_apply,
      Nat.factorization_eq_zero_of_not_dvd (n := a), zero_add]
    intro hd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (h ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp))

/-- x.grp.actions.actions.14.solution -/
theorem actions14 :
    (∀ p ∈ [(2, 2), (3, 3), (4, 4), (5, 5), (6, 5), (7, 7), (8, 8), (9, 9), (10, 7), (11, 11),
        (12, 7)], IsLeast {k | Faithful p.1 k} p.2) ∧
    (∀ n, 2 ≤ n → IsLeast {k | Faithful n k}
      (∑ p ∈ n.primeFactors, p ^ n.factorization p)) ∧
    (∀ n, 2 ≤ n → (IsLeast {k | Faithful n k} n ↔ IsPrimePow n)) := by
  refine ⟨?_, fun n hn => isLeast_ppSum (by omega), fun n hn => ?_⟩
  · have key : ∀ n m, n ≠ 0 → ppSum n = m → IsLeast {k | Faithful n k} m :=
      fun n m hn h => h ▸ isLeast_ppSum hn
    have pp : ∀ p a : ℕ, p.Prime → a ≠ 0 → ppSum (p ^ a) = p ^ a := fun p a => ppSum_primePow
    have h2 : ppSum 2 = 2 := by simpa using pp 2 1 Nat.prime_two one_ne_zero
    have h3 : ppSum 3 = 3 := by simpa using pp 3 1 Nat.prime_three one_ne_zero
    have h4 : ppSum 4 = 4 := by simpa using pp 2 2 Nat.prime_two two_ne_zero
    have h5 : ppSum 5 = 5 := by simpa using pp 5 1 Nat.prime_five one_ne_zero
    have h7 : ppSum 7 = 7 := by simpa using pp 7 1 (by norm_num) one_ne_zero
    have h8 : ppSum 8 = 8 := by simpa using pp 2 3 Nat.prime_two (by norm_num)
    have h9 : ppSum 9 = 9 := by simpa using pp 3 2 Nat.prime_three two_ne_zero
    have h11 : ppSum 11 = 11 := by simpa using pp 11 1 (by norm_num) one_ne_zero
    have h6 : ppSum 6 = 5 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, ppSum_mul (by norm_num) (by norm_num) (by norm_num), h2, h3]
    have h10 : ppSum 10 = 7 := by
      rw [show (10 : ℕ) = 2 * 5 from rfl, ppSum_mul (by norm_num) (by norm_num) (by norm_num),
        h2, h5]
    have h12 : ppSum 12 = 7 := by
      rw [show (12 : ℕ) = 4 * 3 from rfl, ppSum_mul (by norm_num) (by norm_num) (by norm_num),
        h4, h3]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact key _ _ (by norm_num) (by assumption)
  · have h := isLeast_ppSum (n := n) (by omega)
    rw [← ppSum_eq_iff hn]
    exact ⟨fun h' => h.unique h', fun e => by rwa [e] at h⟩

/-! ### Actions, exercise 15 -/

universe u v

/-- x.grp.actions.actions.15.solution -/
theorem actions15 :
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (g : G),
      MulAction.fixedBy X g⁻¹ = MulAction.fixedBy X g) ∧
    (let t : Equiv.Perm (Fin 2) := Equiv.swap 0 1;
      t ^ 2 = 1 ∧ MulAction.fixedBy (Fin 2) (t ^ 2) = Set.univ ∧
        MulAction.fixedBy (Fin 2) t = ∅) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (g : G),
      MulAction.fixedBy X g ⊆ MulAction.fixedBy X (g ^ 2)) ∧
    (let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
      let h : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
      h * g * h⁻¹ = Equiv.swap 1 2 ∧ MulAction.fixedBy (Fin 3) (h * g * h⁻¹) = {0} ∧
        MulAction.fixedBy (Fin 3) g = {2} ∧ h • (2 : Fin 3) = 0 ∧
        MulAction.fixedBy (Fin 3) (h * g * h⁻¹) ≠ MulAction.fixedBy (Fin 3) g) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (g h : G),
      MulAction.fixedBy X (h * g * h⁻¹) = (fun x => h • x) '' MulAction.fixedBy X g) ∧
    (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Finite X] (g h : G),
      Nat.card (MulAction.fixedBy X (h * g * h⁻¹)) = Nat.card (MulAction.fixedBy X g)) := by
  have conj : ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (g h : G),
      MulAction.fixedBy X (h * g * h⁻¹) = (fun x => h • x) '' MulAction.fixedBy X g := by
    intro G X _ _ g h
    ext y
    constructor
    · intro hy
      have hy' : (h * g * h⁻¹) • y = y := hy
      rw [mul_smul, mul_smul] at hy'
      refine ⟨h⁻¹ • y, ?_, smul_inv_smul h y⟩
      show g • h⁻¹ • y = h⁻¹ • y
      conv_rhs => rw [← hy']
      rw [inv_smul_smul]
    · rintro ⟨x, hx, rfl⟩
      have hx' : g • x = x := hx
      show (h * g * h⁻¹) • h • x = h • x
      rw [mul_smul, mul_smul, inv_smul_smul, hx']
  refine ⟨fun G X _ _ g => MulAction.fixedBy_inv X g, ?_, ?_, ?_, conj, ?_⟩
  · have h2 : (Equiv.swap (0 : Fin 2) 1) ^ 2 = 1 := by decide
    refine ⟨h2, ?_, ?_⟩
    · rw [h2]
      ext x
      simp
    · ext x
      simp only [MulAction.mem_fixedBy, Set.mem_empty_iff_false, iff_false, Equiv.Perm.smul_def]
      revert x; decide
  · intro G X _ _ g x hx
    have hx' : g • x = x := hx
    show g ^ 2 • x = x
    rw [sq, mul_smul, hx', hx']
  · intro g h
    have e : h * g * h⁻¹ = Equiv.swap 1 2 := by decide
    have f1 : MulAction.fixedBy (Fin 3) (h * g * h⁻¹) = {0} := by
      rw [e]
      ext x
      simp only [MulAction.mem_fixedBy, Set.mem_singleton_iff, Equiv.Perm.smul_def]
      revert x; decide
    have f2 : MulAction.fixedBy (Fin 3) g = {2} := by
      ext x
      simp only [MulAction.mem_fixedBy, Set.mem_singleton_iff, Equiv.Perm.smul_def]
      revert x; decide
    refine ⟨e, f1, f2, by decide, ?_⟩
    rw [f1, f2, Ne, Set.singleton_eq_singleton_iff]
    decide
  · intro G X _ _ _ g h
    rw [conj G X g h]
    exact Nat.card_image_of_injective (MulAction.injective h) _

/-! ### Rotation of tuples -/

section Rotate

variable (G : Type*) [Group G] (p : ℕ) [NeZero p]

/-- The `p`-tuples with product `1`. -/
abbrev Tup := {v : Fin p → G // (List.ofFn v).prod = 1}

lemma ofFn_rotate (v : Fin p → G) (a : Fin p) :
    List.ofFn (fun i => v (i + a)) = (List.ofFn v).rotate a.val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn, List.length_ofFn]
    congr 1

/-- The cyclic group of order `p` rotates the tuples. -/
instance rot : MulAction (Multiplicative (Fin p)) (Tup G p) where
  smul a v := ⟨fun i => v.1 (i + a.toAdd), by
    rw [ofFn_rotate]
    exact List.prod_rotate_eq_one_of_prod_eq_one v.2 _⟩
  one_smul v := by
    apply Subtype.ext
    funext i
    show v.1 (i + 0) = v.1 i
    rw [add_zero]
  mul_smul a b v := by
    apply Subtype.ext
    funext i
    show v.1 (i + (a.toAdd + b.toAdd)) = v.1 (i + a.toAdd + b.toAdd)
    rw [add_assoc]

end Rotate

/-! ### Cauchy, exercise 1 -/

instance (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [NeZero p] (a : Multiplicative (Fin p)) :
    DecidablePred (· ∈ MulAction.fixedBy (Tup G p) a) := fun v =>
  decidable_of_iff (a • v = v) Iff.rfl

instance (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [NeZero p] :
    DecidablePred (· ∈ MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) := fun v =>
  decidable_of_iff (∀ a : Multiplicative (Fin p), a • v = v) Iff.rfl

lemma orbits_of_burnside (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [NeZero p]
    (n : ℕ)
    (h : ∑ a : Multiplicative (Fin p), Fintype.card (MulAction.fixedBy (Tup G p) a) = n * p) :
    Nat.card (MulAction.orbitRel.Quotient (Multiplicative (Fin p)) (Tup G p)) = n := by
  classical
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_multiplicative,
    Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne p)) h

set_option maxRecDepth 100000 in
/-- x.grp.actions.cauchy.01.solution -/
theorem cauchy01 :
    (Nat.card (Tup (QuaternionGroup 2) 2) = 8 ∧
      Nat.card (MulAction.fixedPoints (Multiplicative (Fin 2)) (Tup (QuaternionGroup 2) 2)) = 2 ∧
      Nat.card (MulAction.orbitRel.Quotient (Multiplicative (Fin 2))
        (Tup (QuaternionGroup 2) 2)) = 5) ∧
    (Nat.card (Tup (Multiplicative (ZMod 9)) 3) = 81 ∧
      Nat.card (MulAction.fixedPoints (Multiplicative (Fin 3))
        (Tup (Multiplicative (ZMod 9)) 3)) = 3 ∧
      Nat.card (MulAction.orbitRel.Quotient (Multiplicative (Fin 3))
        (Tup (Multiplicative (ZMod 9)) 3)) = 29) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · apply orbits_of_burnside; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · apply orbits_of_burnside; decide +kernel

/-! ### Cauchy, exercise 2 -/

/-- x.grp.actions.cauchy.02.solution -/
theorem cauchy02 (G : Type*) [Group G] (a : G) (l : List G) (h : (a :: l).prod = 1) :
    (l ++ [a]).prod = a⁻¹ * (a :: l).prod * a ∧ a⁻¹ * (a :: l).prod * a = a⁻¹ * 1 * a ∧
      a⁻¹ * 1 * a = 1 ∧ (l ++ [a]).prod = 1 := by
  have h1 : (l ++ [a]).prod = a⁻¹ * (a :: l).prod * a := by
    simp
  have h2 : a⁻¹ * (a :: l).prod * a = a⁻¹ * 1 * a := by rw [h]
  have h3 : a⁻¹ * 1 * a = 1 := by simp
  exact ⟨h1, h2, h3, h1.trans (h2.trans h3)⟩

/-! ### Cauchy, exercise 3 -/

lemma fixed_iff (G : Type*) [Group G] (p : ℕ) [NeZero p] (v : Tup G p) :
    v ∈ MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p) ↔
      ∃ a : G, a ^ p = 1 ∧ v.1 = fun _ => a := by
  constructor
  · intro hv
    have hc : ∀ i : Fin p, v.1 i = v.1 0 := by
      intro i
      have := congrArg (fun w : Tup G p => w.1 0) (hv (Multiplicative.ofAdd i))
      have h2 : v.1 (0 + i) = v.1 0 := this
      rwa [zero_add] at h2
    have hf : v.1 = fun _ => v.1 0 := funext hc
    refine ⟨v.1 0, ?_, hf⟩
    have := v.2
    rw [hf, List.ofFn_const, List.prod_replicate] at this
    exact this
  · rintro ⟨a, -, hv⟩ b
    apply Subtype.ext
    funext i
    show v.1 (i + b.toAdd) = v.1 i
    rw [hv]

lemma card_tup (G : Type*) [Group G] [Finite G] (p : ℕ) [NeZero p] :
    Nat.card (Tup G p) = Nat.card G ^ (p - 1) := by
  classical
  haveI := Fintype.ofFinite G
  have e : Tup G p ≃ Equiv.Perm.vectorsProdEqOne G p :=
    Equiv.subtypeEquiv (Equiv.vectorEquivFin G p).symm (fun v => by
      show _ ↔ (List.Vector.toList (List.Vector.ofFn v)).prod = 1
      rw [List.Vector.toList_ofFn])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Equiv.Perm.VectorsProdEqOne.card]

lemma no_power_of_order {G : Type*} [Group G] (g : G) (p : ℕ) (hp : p.Prime)
    (hc : Nat.Coprime (orderOf g) p) (m : ℕ) : orderOf (g ^ m) ≠ p := by
  intro h
  have h1 : p ∣ orderOf g := h ▸ orderOf_pow_dvd m
  have h2 : p ∣ Nat.gcd (orderOf g) p := Nat.dvd_gcd h1 dvd_rfl
  rw [hc] at h2
  exact hp.not_dvd_one h2

/-- x.grp.actions.cauchy.03.solution -/
theorem cauchy03 :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] [NeZero p], p ∣ Nat.card G →
      (Nat.card (Tup G p) = Nat.card G ^ (p - 1) ∧ p ∣ Nat.card (Tup G p)) ∧
      ((∀ v : Tup G p, (Multiplicative.ofAdd (1 : Fin p) • v).1 = fun i => v.1 (i + 1)) ∧
        Nat.card (Multiplicative (Fin p)) = p ∧ IsCyclic (Multiplicative (Fin p)) ∧
        (∀ v : Tup G p, (Multiplicative.ofAdd (1 : Fin p)) ^ p • v = v)) ∧
      (∀ v : Tup G p, v ∈ MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p) ↔
        ∃ a : G, a ^ p = 1 ∧ v.1 = fun _ => a) ∧
      Nat.card (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) ≡
        Nat.card (Tup G p) [MOD p] ∧
      p ∣ Nat.card (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) ∧
      p ≤ Nat.card (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) ∧
      ∃ a : G, a ≠ 1 ∧ a ^ p = 1 ∧ orderOf a = p) ∧
    (∀ (G : Type u) [Group G] (g : G) (p : ℕ), p.Prime → Nat.Coprime (orderOf g) p →
      ∀ m : ℕ, orderOf (g ^ m) ≠ p) ∧
    (∃ g : Equiv.Perm (Fin 3), g ≠ 1 ∧ orderOf g = 3 ∧ ∀ m : ℕ, orderOf (g ^ m) ≠ 2) := by
  refine ⟨?_, fun G _ g p hp hc m => no_power_of_order g p hp hc m, ?_⟩
  swap
  · have h3 : orderOf (finRotate 3) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    refine ⟨finRotate 3, by decide, h3, no_power_of_order _ 2 Nat.prime_two ?_⟩
    rw [h3]; decide
  intro G _ _ p _ _ hdvd
  have hp : p.Prime := Fact.out
  have hcard := card_tup G p
  have hpX : p ∣ Nat.card (Tup G p) := by
    rw [hcard]
    exact dvd_pow hdvd (by have := hp.two_le; omega)
  have hC : Nat.card (Multiplicative (Fin p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fin]
  have hP : IsPGroup p (Multiplicative (Fin p)) := IsPGroup.of_card (n := 1) (by rw [hC, pow_one])
  have hmod := hP.card_modEq_card_fixedPoints (Tup G p)
  have hfix : p ∣ Nat.card (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpX))
  have h1fix : (⟨fun _ => 1, by simp⟩ : Tup G p) ∈
      MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p) :=
    (fixed_iff G p _).mpr ⟨1, one_pow _, rfl⟩
  have hpos : 0 < Nat.card (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) := by
    haveI : Nonempty (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) := ⟨⟨_, h1fix⟩⟩
    exact Nat.card_pos
  have hple := Nat.le_of_dvd hpos hfix
  refine ⟨⟨hcard, hpX⟩, ⟨fun v => rfl, hC, isCyclic_of_prime_card hC, fun v => ?_⟩,
    fixed_iff G p, hmod.symm, hfix, hple, ?_⟩
  · have : (Multiplicative.ofAdd (1 : Fin p)) ^ p = 1 := by
      have h := pow_card_eq_one' (G := Multiplicative (Fin p))
        (x := Multiplicative.ofAdd (1 : Fin p))
      rwa [hC] at h
    rw [this, one_smul]
  · have : 1 < Nat.card (MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p)) :=
      lt_of_lt_of_le hp.one_lt hple
    haveI := Finite.one_lt_card_iff_nontrivial.mp this
    obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (⟨_, h1fix⟩ :
      MulAction.fixedPoints (Multiplicative (Fin p)) (Tup G p))
    obtain ⟨a, hap, hwa⟩ := (fixed_iff G p w).mp hw
    have ha1 : a ≠ 1 := by
      intro h
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      show w.1 = fun _ => 1
      rw [hwa, h]
    exact ⟨a, ha1, hap, orderOf_eq_prime hap ha1⟩

/-! ### Cauchy, exercise 6 -/

lemma elements_eq_subgroups (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) :
    Nat.card {g : G // orderOf g = p} =
      Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) := by
  classical
  haveI := Fintype.ofFinite G
  haveI : Fact p.Prime := ⟨hp⟩
  have e : {g : G // orderOf g = p} ≃
      Σ H : {H : Subgroup G // Nat.card H = p}, {h : H.1 // h ≠ 1} :=
    { toFun := fun g => ⟨⟨Subgroup.zpowers g.1, by rw [Nat.card_zpowers, g.2]⟩,
        ⟨⟨g.1, Subgroup.mem_zpowers _⟩, fun h => by
          have h1 : g.1 = 1 := congrArg Subtype.val h
          have := g.2
          rw [h1, orderOf_one] at this
          exact hp.one_lt.ne this⟩⟩
      invFun := fun x => ⟨(x.2.1 : G), by
        rw [Subgroup.orderOf_coe]
        exact orderOf_eq_prime (by
          have h := pow_card_eq_one' (G := x.1.1) (x := x.2.1)
          rwa [x.1.2] at h) x.2.2⟩
      left_inv := fun g => rfl
      right_inv := fun x => by
        obtain ⟨⟨H, hH⟩, ⟨⟨h, hm⟩, hne⟩⟩ := x
        have ho : orderOf h = p := by
          rw [← Subgroup.orderOf_mk (H := H) h hm]
          exact orderOf_eq_prime (by
            have h' := pow_card_eq_one' (G := H) (x := ⟨h, hm⟩)
            rwa [hH] at h') hne
        have hz : Subgroup.zpowers h = H :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm)
            (by rw [Nat.card_zpowers, ho, hH])
        subst hz
        rfl }
  haveI := Fintype.ofFinite {H : Subgroup G // Nat.card H = p}
  have hf : ∀ H : {H : Subgroup G // Nat.card H = p}, Nat.card {h : H.1 // h ≠ 1} = p - 1 := by
    intro H
    haveI := Fintype.ofFinite H.1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, H.2]
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun H _ => hf H), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

open DihedralGroup in
/-- x.grp.actions.cauchy.06.solution -/
theorem cauchy06 (n : ℕ) (hn : 3 ≤ n) :
    (Odd n → Nat.card {g : DihedralGroup n // orderOf g = 2} = n ∧
      Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} = n) ∧
    (Even n → Nat.card {g : DihedralGroup n // orderOf g = 2} = n + 1 ∧
      Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} = n + 1) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 * n → p ∣ n ∧
      Nat.card {g : DihedralGroup n // orderOf g = p} = p - 1 ∧
      Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = p} = 1) := by
  haveI : NeZero n := ⟨by omega⟩
  have hr : ∀ i : ZMod n, orderOf (r i : DihedralGroup n) = addOrderOf i := by
    intro i
    rcases eq_or_ne i 0 with h | h
    · rw [h, addOrderOf_zero, r_zero, orderOf_one]
    · have hv : i.val ≠ 0 := fun h' => h ((ZMod.val_eq_zero i).mp h')
      conv_rhs => rw [← ZMod.natCast_zmod_val i]
      rw [ZMod.addOrderOf_coe' _ hv, orderOf_r]
  have split : ∀ p : ℕ, Nat.card {g : DihedralGroup n // orderOf g = p} =
      Nat.card {i : ZMod n // addOrderOf i = p} + (if p = 2 then n else 0) := by
    intro p
    let f : {i : ZMod n // addOrderOf i = p} ⊕ {_i : ZMod n // p = 2} →
        {g : DihedralGroup n // orderOf g = p} :=
      Sum.elim (fun i => ⟨r i.1, (hr _).trans i.2⟩)
        (fun i => ⟨sr i.1, (orderOf_sr _).trans i.2.symm⟩)
    have hf : Function.Bijective f := by
      constructor
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
          have h' := congrArg Subtype.val h <;> simp [f] at h' <;> simp [h']
      · rintro ⟨g, hg⟩
        cases g with
        | r i => exact ⟨Sum.inl ⟨i, (hr i).symm.trans hg⟩, rfl⟩
        | sr i => exact ⟨Sum.inr ⟨i, hg.symm.trans (orderOf_sr i)⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum]
    congr 1
    split_ifs with h
    · rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => h)), Nat.card_zmod]
    · haveI : IsEmpty {_i : ZMod n // p = 2} := ⟨fun x => h x.2⟩
      exact Nat.card_of_isEmpty
  have rot : ∀ p : ℕ, p ∣ n → Nat.card {i : ZMod n // addOrderOf i = p} = p.totient := by
    intro p hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsAddCyclic.card_addOrderOf_eq_totient (by rwa [ZMod.card])
  have sub2 : Nat.card {H : Subgroup (DihedralGroup n) // Nat.card H = 2} =
      Nat.card {g : DihedralGroup n // orderOf g = 2} := by
    rw [elements_eq_subgroups _ 2 Nat.prime_two]
    omega
  refine ⟨fun ho => ?_, fun he => ?_, fun p hp hp2 hd => ?_⟩
  · have h0 : Nat.card {i : ZMod n // addOrderOf i = 2} = 0 := by
      haveI : IsEmpty {i : ZMod n // addOrderOf i = 2} := ⟨fun x => by
        have h1 : addOrderOf x.1 ∣ n := by
          have := addOrderOf_dvd_card (x := x.1)
          rwa [ZMod.card] at this
        rw [x.2] at h1
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h1)⟩
      exact Nat.card_of_isEmpty
    have h := split 2
    rw [h0, if_pos rfl, zero_add] at h
    exact ⟨h, sub2.trans h⟩
  · have h := split 2
    rw [rot 2 (even_iff_two_dvd.mp he), if_pos rfl, Nat.totient_two, add_comm] at h
    exact ⟨h, sub2.trans h⟩
  · have hpn : p ∣ n := by
      rcases hp.dvd_mul.mp hd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
      · exact h
    have h := split p
    rw [rot p hpn, if_neg hp2, add_zero, Nat.totient_prime hp] at h
    refine ⟨hpn, h, ?_⟩
    rw [elements_eq_subgroups _ p hp] at h
    have : 0 < p - 1 := by have := hp.two_le; omega
    exact Nat.eq_of_mul_eq_mul_right this (by rw [h, one_mul])

/-! ### Cauchy, exercise 7 -/

/-- x.grp.actions.cauchy.07.solution -/
theorem cauchy07 (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (hp : p ∣ Nat.card G) :
    (Subgroup.centralizer ({1} : Set G) = ⊤) ∧
    (∃ a : G, p ∣ Nat.card (Subgroup.centralizer ({a} : Set G))) ∧
    (∀ a ∈ Subgroup.center G, Subgroup.centralizer ({a} : Set G) = ⊤ ∧
      ¬ Nat.card (Subgroup.centralizer ({a} : Set G)) < Nat.card G) ∧
    (∀ a : G, ∀ x : Subgroup.centralizer ({a} : Set G), orderOf x = p → orderOf (x : G) = p) ∧
    (∀ a ∉ Subgroup.center G, Subgroup.centralizer ({a} : Set G) ≠ ⊤ ∧
      Nat.card (Subgroup.centralizer ({a} : Set G)) < Nat.card G) ∧
    ((∀ a ∉ Subgroup.center G, ¬ p ∣ Nat.card (Subgroup.centralizer ({a} : Set G))) →
      p ∣ Nat.card (Subgroup.center G)) := by
  classical
  have hp' : p.Prime := Fact.out
  have central : ∀ a : G, Subgroup.centralizer ({a} : Set G) = ⊤ ↔ a ∈ Subgroup.center G := by
    intro a
    rw [Subgroup.centralizer_eq_top_iff_subset]
    simp
  have h1 : Subgroup.centralizer ({1} : Set G) = ⊤ := (central 1).mpr (one_mem _)
  refine ⟨h1, ⟨1, by rw [h1, Subgroup.card_top]; exact hp⟩, fun a ha => ?_,
    fun a x hx => by rw [Subgroup.orderOf_coe, hx], fun a ha => ?_, fun h => ?_⟩
  · have := (central a).mpr ha
    refine ⟨this, ?_⟩
    rw [this, Subgroup.card_top]
    exact lt_irrefl _
  · have hne : Subgroup.centralizer ({a} : Set G) ≠ ⊤ := fun e => ha ((central a).mp e)
    refine ⟨hne, lt_of_le_of_ne (Subgroup.card_le_card_group _) fun e => ?_⟩
    exact hne (Subgroup.eq_top_of_card_eq _ e)
  · have eq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
    have hsum : p ∣ ∑ᶠ x ∈ ConjClasses.noncenter G, Nat.card x.carrier := by
      refine finsum_mem_induction (fun m => p ∣ m) (dvd_zero p) (fun _ _ => dvd_add) ?_
      intro c hc
      obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
      have ha : a ∉ Subgroup.center G := by
        intro ha
        have hnt : (ConjClasses.mk a).carrier.Nontrivial := hc
        obtain ⟨b, hb, c, hc', hbc⟩ := hnt
        have key : ∀ d ∈ (ConjClasses.mk a).carrier, d = a := by
          intro d hd
          rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hd
          obtain ⟨u, hu⟩ := isConj_iff.mp hd.symm
          rw [← hu, Subgroup.mem_center_iff.mp ha (u : G), mul_inv_cancel_right]
        exact hbc ((key b hb).trans (key c hc').symm)
      have hidx : Nat.card (ConjClasses.mk a).carrier =
          (Subgroup.centralizer ({a} : Set G)).index := by
        rw [← ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq,
          ← MulAction.index_stabilizer, ConjAct.stabilizer_eq_centralizer]
        rfl
      have hmul := Subgroup.card_mul_index (Subgroup.centralizer ({a} : Set G))
      rw [← hmul] at hp
      rcases hp'.dvd_mul.mp hp with h' | h'
      · exact absurd h' (h a ha)
      · rwa [hidx]
    rw [← eq] at hp
    exact (Nat.dvd_add_left hsum).mp hp

end Arche.Lessons.Sol.L3.B02
