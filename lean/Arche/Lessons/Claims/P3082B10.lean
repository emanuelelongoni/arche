import Mathlib

/-! Certificates for claims of the inquiry on elimination. -/

namespace Arche.Lessons.Claims.P3082B10

open Matrix Finset

/-! ### Rooks -/

/-- One allowed operation: a multiple of a row is added to a later row, or a multiple of a
column to a later column. -/
inductive Step {K : Type*} [Field K] {n : ℕ} :
    Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K → Prop
  | row (A : Matrix (Fin n) (Fin n) K) (i k : Fin n) (h : i < k) (c : K) :
      Step A (transvection k i c * A)
  | col (A : Matrix (Fin n) (Fin n) K) (j l : Fin n) (h : j < l) (c : K) :
      Step A (A * transvection j l c)

/-- Exactly one entry other than zero in each row and in each column. -/
def OnePerLine {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i, ∃! j, B i j ≠ 0) ∧ (∀ j, ∃! i, B i j ≠ 0)

section Rooks

variable {K : Type*} [Field K] {n : ℕ}

lemma step_det {A B : Matrix (Fin n) (Fin n) K} (h : Step A B) : B.det = A.det := by
  cases h with
  | row i k h c => rw [det_mul, det_transvection_of_ne _ _ (ne_of_gt h), one_mul]
  | col j l h c => rw [det_mul, det_transvection_of_ne _ _ (ne_of_lt h), mul_one]

lemma reach_det {A B : Matrix (Fin n) (Fin n) K} (h : Relation.ReflTransGen Step A B) :
    B.det = A.det := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [step_det h, ih]

lemma reach_cols (B : Matrix (Fin n) (Fin n) K) (j : Fin n) (c : Fin n → K)
    (s : Finset (Fin n)) (hs : ∀ l ∈ s, j < l) :
    ∃ C, Relation.ReflTransGen Step B C ∧
      ∀ a b, C a b = B a b + if b ∈ s then c b * B a j else 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨B, .refl, by simp⟩
  | insert l s hl ih =>
    obtain ⟨C, hC, hv⟩ := ih fun x hx => hs x (mem_insert_of_mem hx)
    have hjl : j < l := hs l (mem_insert_self _ _)
    refine ⟨C * transvection j l (c l), hC.tail (.col C j l hjl _), fun a b => ?_⟩
    have hj : j ∉ s := fun h => lt_irrefl j (hs j (mem_insert_of_mem h))
    by_cases hb : b = l
    · subst hb
      rw [mul_transvection_apply_same, hv, hv]
      simp [hl, hj]
    · rw [mul_transvection_apply_of_ne _ _ _ _ hb, hv]
      simp [hb]

lemma reach_rows (B : Matrix (Fin n) (Fin n) K) (k : Fin n) (c : Fin n → K)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, k < i) :
    ∃ C, Relation.ReflTransGen Step B C ∧
      ∀ a b, C a b = B a b + if a ∈ s then c a * B k b else 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨B, .refl, by simp⟩
  | insert l s hl ih =>
    obtain ⟨C, hC, hv⟩ := ih fun x hx => hs x (mem_insert_of_mem hx)
    have hkl : k < l := hs l (mem_insert_self _ _)
    refine ⟨transvection l k (c l) * C, hC.tail (.row C k l hkl _), fun a b => ?_⟩
    have hk : k ∉ s := fun h => lt_irrefl k (hs k (mem_insert_of_mem h))
    by_cases ha : a = l
    · subst ha
      rw [transvection_mul_apply_same, hv, hv]
      simp [hl, hk]
    · rw [transvection_mul_apply_of_ne _ _ _ _ ha, hv]
      simp [ha]

lemma reach_upto (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    ∀ m ≤ n, ∃ B, Relation.ReflTransGen Step A B ∧
      ∀ i : Fin n, i.val < m → ∃ j, B i j ≠ 0 ∧ (∀ b, b ≠ j → B i b = 0) ∧
        (∀ a, a ≠ i → B a j = 0) := by
  classical
  intro m
  induction m with
  | zero => intro _; exact ⟨A, .refl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨B, hB, hinv⟩ := ih (by omega)
    set k : Fin n := ⟨m, by omega⟩ with hk
    have hdet : B.det ≠ 0 := by rw [reach_det hB]; exact hA
    have hrow : (univ.filter fun b => B k b ≠ 0).Nonempty := by
      by_contra h
      apply hdet
      refine det_eq_zero_of_row_eq_zero k fun b => ?_
      by_contra hb
      exact h ⟨b, by simpa using hb⟩
    set j := (univ.filter fun b => B k b ≠ 0).min' hrow with hj
    have hkj : B k j ≠ 0 := by
      have := (univ.filter fun b => B k b ≠ 0).min'_mem hrow
      simpa [← hj] using this
    have hmin : ∀ b, b < j → B k b = 0 := by
      intro b hb
      by_contra h
      have : j ≤ b := min'_le _ b (by simpa using h)
      exact absurd hb (not_lt.mpr this)
    have hold : ∀ i : Fin n, i.val < m → B i j = 0 := by
      intro i hi
      obtain ⟨σ, _, h2, h3⟩ := hinv i hi
      refine h2 j fun h => ?_
      have : B k σ = 0 := h3 k (fun e => by
        have := congrArg Fin.val e
        simp [hk] at this; omega)
      exact hkj (h ▸ this)
    obtain ⟨C, hC, hCv⟩ := reach_cols B j (fun b => -(B k b / B k j))
      (univ.filter fun b => j < b) (by simp)
    obtain ⟨D, hD, hDv⟩ := reach_rows C k (fun a => -(C a j / C k j))
      (univ.filter fun a => k < a) (by simp)
    have hCj : ∀ a, C a j = B a j := fun a => by rw [hCv]; simp
    have hCk : ∀ b, b ≠ j → C k b = 0 := by
      intro b hb
      rw [hCv]
      by_cases h : j < b
      · simp [h]; field_simp; ring
      · have : b < j := lt_of_le_of_ne (not_lt.mp h) hb
        simp [h, hmin b this]
    have hDb : ∀ a b, b ≠ j → D a b = C a b := fun a b hb => by
      rw [hDv, hCk b hb]; simp
    refine ⟨D, hB.trans (hC.trans hD), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · obtain ⟨σ, h1, h2, h3⟩ := hinv i hi'
      have hσk : B k σ = 0 := h3 k (fun e => by
        have := congrArg Fin.val e
        simp [hk] at this; omega)
      have hσj : σ ≠ j := fun e => hkj (e ▸ hσk)
      have hCσ : ∀ a, C a σ = B a σ := fun a => by
        rw [hCv]; simp [hσk]
      have hik : ¬ k < i := by
        intro h
        have : m < i.val := h
        omega
      have hDi : ∀ b, D i b = C i b := fun b => by rw [hDv]; simp [hik]
      have hCi : ∀ b, C i b = B i b := fun b => by rw [hCv]; simp [hold i hi']
      refine ⟨σ, ?_, ?_, ?_⟩
      · rw [hDi, hCi]; exact h1
      · intro b hb; rw [hDi, hCi]; exact h2 b hb
      · intro a ha; rw [hDb a σ hσj, hCσ]; exact h3 a ha
    · have hik : i = k := Fin.ext (by simpa [hk] using hi')
      subst i
      have hDk : ∀ b, D k b = C k b := fun b => by rw [hDv]; simp
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [hDk, hCj]; exact hkj
      · intro b hb; rw [hDk]; exact hCk b hb
      · intro a ha
        rcases lt_or_gt_of_ne ha with h | h
        · have h' : a.val < m := h
          have hka : ¬ k < a := not_lt.mpr h.le
          rw [hDv]; simp [hka, hCj, hold a h']
        · rw [hDv]; simp [h, hCj]; field_simp; ring

/-- The corner of the first `p` rows and `q` columns. -/
def corner (A : Matrix (Fin n) (Fin n) K) (p q : ℕ) (hp : p ≤ n) (hq : q ≤ n) :
    Matrix (Fin p) (Fin q) K :=
  A.submatrix (Fin.castLE hp) (Fin.castLE hq)

lemma corner_step {A B : Matrix (Fin n) (Fin n) K} (h : Step A B) (p q : ℕ) (hp : p ≤ n)
    (hq : q ≤ n) : (corner B p q hp hq).rank = (corner A p q hp hq).rank := by
  cases h with
  | row i k h c =>
    by_cases hk : k.val < p
    · have hi : i.val < p := lt_trans (Fin.lt_def.mp h) hk
      have e : corner (transvection k i c * A) p q hp hq
          = transvection (⟨k, hk⟩ : Fin p) ⟨i, hi⟩ c * corner A p q hp hq := by
        ext a b
        by_cases ha : a = ⟨k, hk⟩
        · subst a
          rw [transvection_mul_apply_same]
          have : Fin.castLE hp ⟨k, hk⟩ = k := Fin.ext rfl
          simp only [corner, submatrix_apply, this, transvection_mul_apply_same]
          rfl
        · have : Fin.castLE hp a ≠ k := fun e => ha (Fin.ext (congrArg Fin.val e :))
          rw [transvection_mul_apply_of_ne _ _ _ _ ha]
          simp only [corner, submatrix_apply, transvection_mul_apply_of_ne _ _ _ _ this]
      rw [e]
      refine rank_mul_eq_right_of_isUnit_det _ _ ?_
      rw [det_transvection_of_ne]
      · exact isUnit_one
      · intro e
        have := congrArg Fin.val e
        simp at this
        exact (ne_of_gt h) (Fin.ext this)
    · congr 1
      ext a b
      have : Fin.castLE hp a ≠ k := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      simp only [corner, submatrix_apply, transvection_mul_apply_of_ne _ _ _ _ this]
  | col j l h c =>
    by_cases hl : l.val < q
    · have hj : j.val < q := lt_trans (Fin.lt_def.mp h) hl
      have e : corner (A * transvection j l c) p q hp hq
          = corner A p q hp hq * transvection (⟨j, hj⟩ : Fin q) ⟨l, hl⟩ c := by
        ext a b
        by_cases hb : b = ⟨l, hl⟩
        · subst b
          rw [mul_transvection_apply_same]
          have : Fin.castLE hq ⟨l, hl⟩ = l := Fin.ext rfl
          simp only [corner, submatrix_apply, this, mul_transvection_apply_same]
          rfl
        · have : Fin.castLE hq b ≠ l := fun e => hb (Fin.ext (congrArg Fin.val e :))
          rw [mul_transvection_apply_of_ne _ _ _ _ hb]
          simp only [corner, submatrix_apply, mul_transvection_apply_of_ne _ _ _ _ this]
      rw [e]
      refine rank_mul_eq_left_of_isUnit_det _ _ ?_
      rw [det_transvection_of_ne]
      · exact isUnit_one
      · intro e
        have := congrArg Fin.val e
        simp at this
        exact (ne_of_lt h) (Fin.ext this)
    · congr 1
      ext a b
      have : Fin.castLE hq b ≠ l := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      simp only [corner, submatrix_apply, mul_transvection_apply_of_ne _ _ _ _ this]

lemma corner_reach {A B : Matrix (Fin n) (Fin n) K} (h : Relation.ReflTransGen Step A B)
    (p q : ℕ) (hp : p ≤ n) (hq : q ≤ n) :
    (corner B p q hp hq).rank = (corner A p q hp hq).rank := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [corner_step h, ih]

lemma corner_rank_count (B : Matrix (Fin n) (Fin n) K) (σ : Fin n → Fin n)
    (hσ : Function.Injective σ) (hB : ∀ i j, B i j ≠ 0 ↔ j = σ i) (p q : ℕ) (hp : p ≤ n)
    (hq : q ≤ n) :
    (corner B p q hp hq).rank
      = Fintype.card {i : Fin p // (σ (Fin.castLE hp i)).val < q} := by
  let τ : {i : Fin p // (σ (Fin.castLE hp i)).val < q} → Fin q := fun i => ⟨_, i.2⟩
  have τinj : Function.Injective τ := by
    intro a b h
    have : σ (Fin.castLE hp a.1) = σ (Fin.castLE hp b.1) := Fin.ext (congrArg Fin.val h :)
    have := hσ this
    exact Subtype.ext (Fin.ext (congrArg Fin.val this :))
  let u : {i : Fin p // (σ (Fin.castLE hp i)).val < q} → Kˣ := fun i =>
    Units.mk0 (B (Fin.castLE hp i.1) (σ (Fin.castLE hp i.1))) ((hB _ _).mpr rfl)
  let v := u • (⇑(Pi.basisFun K (Fin q)) ∘ τ)
  have li : LinearIndependent K v :=
    ((Pi.basisFun K (Fin q)).linearIndependent.comp τ τinj).units_smul u
  have zero : ∀ a b, b ≠ σ a → B a b = 0 := fun a b h => by
    by_contra h'
    exact h ((hB a b).mp h')
  have hrow : ∀ i : {i : Fin p // (σ (Fin.castLE hp i)).val < q},
      (corner B p q hp hq).row i.1 = v i := by
    intro i
    funext b
    simp only [v, u, Pi.smul_apply', Function.comp_apply, Pi.basisFun_apply, Pi.smul_apply,
      Units.smul_def, Units.val_mk0, row, corner, submatrix_apply, smul_eq_mul, τ]
    by_cases h : b = τ i
    · have e : Fin.castLE hq b = σ (Fin.castLE hp i.1) := Fin.ext (by simp [h, τ])
      simp only [τ] at h
      rw [e, ← h]; simp
    · have e : Fin.castLE hq b ≠ σ (Fin.castLE hp i.1) := fun e =>
        h (Fin.ext (congrArg Fin.val e :))
      simp only [τ] at h
      rw [zero _ _ e, Pi.single_eq_of_ne h, mul_zero]
  have hspan : Submodule.span K (Set.range (corner B p q hp hq).row)
      = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : (σ (Fin.castLE hp i)).val < q
      · rw [hrow ⟨i, h⟩]; exact Submodule.subset_span ⟨_, rfl⟩
      · have : (corner B p q hp hq).row i = 0 := by
          funext b
          refine zero _ _ fun e => h ?_
          rw [← e]; simp
        rw [this]; exact Submodule.zero_mem _
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i.1, hrow i⟩
  rw [← finrank_span_range_row, hspan, finrank_span_eq_card li]

lemma perm_of_onePerLine {B : Matrix (Fin n) (Fin n) K} (h : OnePerLine B) :
    ∃ σ : Fin n → Fin n, Function.Injective σ ∧ ∀ i j, B i j ≠ 0 ↔ j = σ i := by
  choose σ h1 h2 using h.1
  refine ⟨σ, fun a b hab => ?_, fun i j => ⟨h2 i j, fun e => e ▸ h1 i⟩⟩
  exact (h.2 (σ a)).unique (h1 a) (hab ▸ h1 b)

/-- `rooks` -/
theorem rooks (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    (∃ B, Relation.ReflTransGen Step A B ∧ OnePerLine B) ∧
    (∀ B B', Relation.ReflTransGen Step A B → OnePerLine B →
      Relation.ReflTransGen Step A B' → OnePerLine B' → ∀ i j, B i j ≠ 0 ↔ B' i j ≠ 0) := by
  constructor
  · have hd : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).mp hA).ne_zero
    obtain ⟨B, hB, h⟩ := reach_upto A hd n le_rfl
    choose σ h1 h2 h3 using fun i : Fin n => h i i.isLt
    have nz : ∀ i j, B i j ≠ 0 → j = σ i := fun i j hij => by
      by_contra e; exact hij (h2 i j e)
    have σinj : Function.Injective σ := by
      intro a b hab
      by_contra e
      exact h1 b (hab ▸ h3 a b (Ne.symm e))
    refine ⟨B, hB, fun i => ⟨σ i, h1 i, nz i⟩, fun j => ?_⟩
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective σinj j
    refine ⟨i, hi ▸ h1 i, fun a ha => ?_⟩
    exact σinj ((nz a j ha).symm.trans hi.symm)
  · intro B B' hB hm hB' hm'
    obtain ⟨σ, σi, hσ⟩ := perm_of_onePerLine hm
    obtain ⟨τ, τi, hτ⟩ := perm_of_onePerLine hm'
    have key : ∀ p q (hp : p ≤ n), q ≤ n →
        (univ.filter fun i : Fin p => (σ (Fin.castLE hp i)).val < q).card
        = (univ.filter fun i : Fin p => (τ (Fin.castLE hp i)).val < q).card := by
      intro p q hp hq
      rw [← Fintype.card_subtype, ← Fintype.card_subtype,
        ← corner_rank_count B σ σi hσ p q hp hq, ← corner_rank_count B' τ τi hτ p q hp hq,
        corner_reach hB, corner_reach hB']
    have succ : ∀ (f : Fin n → Fin n) (i : Fin n) (q : ℕ),
        (univ.filter fun a : Fin (i.val + 1) => (f (Fin.castLE i.isLt a)).val < q).card
        = (univ.filter fun a : Fin i.val => (f (Fin.castLE i.isLt.le a)).val < q).card
          + if (f i).val < q then 1 else 0 := by
      intro f i q
      rw [card_filter, card_filter, Fin.sum_univ_castSucc]
      rfl
    have eq : ∀ i, σ i = τ i := by
      intro i
      have h : ∀ q ≤ n, ((σ i).val < q ↔ (τ i).val < q) := by
        intro q hq
        have a := key (i.val + 1) q i.isLt hq
        have b := key i.val q i.isLt.le hq
        rw [succ σ i q, succ τ i q] at a
        split_ifs at a <;> omega
      apply Fin.ext
      have h1 := h ((σ i).val + 1) (σ i).isLt
      have h2 := h ((τ i).val + 1) (τ i).isLt
      omega
    intro i j
    rw [hσ, hτ, eq]

end Rooks

/-! ### Number of square choices -/

lemma isSquare_iff_even (N : ℕ) (hN : N ≠ 0) : IsSquare N ↔ ∀ p, Even (N.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := fun h => hN (by simp [h])
    rw [Nat.factorization_mul hr hr]
    exact ⟨_, rfl⟩
  · intro h
    refine ⟨∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [← prod_mul_distrib, Finsupp.prod, Nat.support_factorization]
    refine prod_congr rfl fun p _ => ?_
    rw [← pow_add]
    congr 1
    obtain ⟨k, hk⟩ := h p
    omega

/-- `number-of-square-choices` -/
theorem number_of_square_choices (m n : ℕ) (S : Finset ℕ) (hS : S.card = n)
    (hprime : ∀ p ∈ S, p.Prime) (f : Fin m → ℕ) (hf : ∀ i, 0 < f i)
    (hdiv : ∀ i p, p.Prime → p ∣ f i → p ∈ S) :
    ∃ d : ℕ, (m : ℤ) - n ≤ d ∧
      Nat.card {s : Finset (Fin m) // IsSquare (∏ i ∈ s, f i)} = 2 ^ d := by
  classical
  let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun v p => ∑ i, v i * ((f i).factorization p : ZMod 2)
      map_add' := fun v w => by
        funext p; simp [add_mul, sum_add_distrib]
      map_smul' := fun c v => by
        funext p; simp [mul_sum, mul_assoc] }
  refine ⟨Module.finrank (ZMod 2) (LinearMap.ker φ), ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS] at h2
    rw [Module.finrank_fin_fun] at h1
    omega
  · have z2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    let e : Finset (Fin m) ≃ (Fin m → ZMod 2) :=
      { toFun := fun s i => if i ∈ s then 1 else 0
        invFun := fun v => univ.filter fun i => v i = 1
        left_inv := fun s => by ext i; simp
        right_inv := fun v => by
          funext i
          by_cases h : v i = 1
          · simp [h]
          · have : v i = 0 := by
              by_contra h0; exact h (z2 _ h0)
            simp [this] }
    have key : ∀ s : Finset (Fin m), IsSquare (∏ i ∈ s, f i) ↔ e s ∈ LinearMap.ker φ := by
      intro s
      have hne : ∏ i ∈ s, f i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hf i).ne'
      have hfac : ∀ p, (∏ i ∈ s, f i).factorization p = ∑ i ∈ s, (f i).factorization p := by
        intro p
        rw [Nat.factorization_prod fun i _ => (hf i).ne', Finsupp.finsetSum_apply]
      have hφ : ∀ p : S, φ (e s) p = (((∏ i ∈ s, f i).factorization p : ℕ) : ZMod 2) := by
        intro p
        simp [φ, e, hfac, ite_mul, sum_ite_mem]
      rw [isSquare_iff_even _ hne, LinearMap.mem_ker, funext_iff]
      constructor
      · intro h p
        rw [hφ, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]
        exact h p
      · intro h p
        by_cases hp : p ∈ S
        · have := h ⟨p, hp⟩
          rw [hφ, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even] at this
          exact this
        · have : (∏ i ∈ s, f i).factorization p = 0 := by
            rw [hfac]
            refine sum_eq_zero fun i _ => ?_
            by_cases hpp : p.Prime
            · exact Nat.factorization_eq_zero_of_not_dvd fun h => hp (hdiv i p hpp h)
            · exact Nat.factorization_eq_zero_of_not_prime _ hpp
          rw [this]; exact ⟨0, rfl⟩
    rw [Nat.card_congr (e.subtypeEquiv key), Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]

/-! ### Counting atoms -/

/-- `counting-atoms` -/
theorem counting_atoms :
    (∀ a c d e f g : ℤ,
      (2 = d ∧ 2 = 2 * e ∧ c = d + e ∧ 2 * a + 2 * c = 2 * g ∧
        2 * a + 8 + 4 * c = 4 * d + 4 * e + 2 * f + g) ↔
      (c = 3 ∧ d = 2 ∧ e = 1 ∧ g = a + 3 ∧ a + 5 = 2 * f)) ∧
    (∀ a : ℤ, (∃ c d e g : ℤ, 2 = d ∧ 2 = 2 * e ∧ c = d + e ∧ 2 * a + 2 * c = 2 * g ∧
        2 * a + 8 + 4 * c = 4 * d + 4 * e + 2 * a + g) ↔ a = 5) := by
  constructor
  · intro a c d e f g
    omega
  · intro a
    constructor
    · rintro ⟨c, d, e, g, h⟩
      omega
    · intro h
      exact ⟨3, 2, 1, 8, by omega⟩

/-! ### Drops on average -/

/-- `drops-on-average` -/
theorem drops_on_average (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ range n, (1 : ℝ) / (1 - (2 : ℝ) ^ ((r : ℤ) - n)) < n + 2 := by
  have h2 : ∀ r : ℕ, (2 : ℝ) ^ ((r : ℤ) - n) = 2 ^ r / 2 ^ n := fun r => by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have hle : ∀ r ∈ range n, (1 : ℝ) / (1 - (2 : ℝ) ^ ((r : ℤ) - n))
      ≤ 1 + 2 * (2 ^ r / 2 ^ n) := by
    intro r hr
    rw [h2]
    have hr' : r + 1 ≤ n := by have := mem_range.mp hr; omega
    set x : ℝ := 2 ^ r / 2 ^ n with hx
    have x0 : 0 ≤ x := by positivity
    have x1 : x ≤ 1 / 2 := by
      have : (2 : ℝ) ^ (r + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hr'
      rw [hx, div_le_iff₀ (by positivity)]
      rw [pow_succ] at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have geo : ∑ r ∈ range n, (2 : ℝ) ^ r = 2 ^ n - 1 := by
    rw [geom_sum_eq (by norm_num)]; norm_num
  calc _ ≤ ∑ r ∈ range n, (1 + 2 * ((2 : ℝ) ^ r / 2 ^ n)) := sum_le_sum hle
    _ = n + 2 * ((2 ^ n - 1) / 2 ^ n) := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, geo]; simp
    _ < n + 2 := by
      have : ((2 : ℝ) ^ n - 1) / 2 ^ n < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith

/-! ### A loop in every order -/

section Elim

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The graph after the removal of `v`: the remaining neighbours of `v` are joined. -/
def fill (G : SimpleGraph V) (R : Finset V) (v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel fun a b => a ∈ R.erase v ∧ b ∈ R.erase v ∧ G.Adj v a ∧ G.Adj v b

open Classical in
/-- The new edges that arise when `v` is removed. -/
noncomputable def newEdges (G : SimpleGraph V) (R : Finset V) (v : V) : Finset (Sym2 V) :=
  (fill G R v).edgeFinset \ G.edgeFinset

/-- The number of new edges when the vertices are removed in the order of the list. -/
noncomputable def countNew : SimpleGraph V → Finset V → List V → ℕ
  | _, _, [] => 0
  | G, R, v :: l => (newEdges G R v).card + countNew (fill G R v) (R.erase v) l

lemma fill_adj (G : SimpleGraph V) (R : Finset V) (v a b : V) :
    (fill G R v).Adj a b ↔ G.Adj a b ∨
      (a ≠ b ∧ a ∈ R.erase v ∧ b ∈ R.erase v ∧ G.Adj v a ∧ G.Adj v b) := by
  simp only [fill, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  tauto

lemma newEdges_empty (G : SimpleGraph V) (R : Finset V) (v : V)
    (h : ∀ a b, a ≠ b → a ∈ R.erase v → b ∈ R.erase v → G.Adj v a → G.Adj v b → G.Adj a b) :
    newEdges G R v = ∅ := by
  have : fill G R v = G := by
    ext a b
    rw [fill_adj]
    constructor
    · rintro (h' | ⟨h1, h2, h3, h4, h5⟩)
      · exact h'
      · exact h a b h1 h2 h3 h4 h5
    · exact Or.inl
  unfold newEdges
  simp [this]

lemma countNew_small (l : List V) : ∀ (G : SimpleGraph V) (R : Finset V), R.card ≤ 2 →
    l.Nodup → (∀ x ∈ l, x ∈ R) → countNew G R l = 0 := by
  induction l with
  | nil => intros; rfl
  | cons v l ih =>
    intro G R hR hl hsub
    have hv : v ∈ R := hsub v (by simp)
    have hc : (R.erase v).card ≤ 1 := by rw [card_erase_of_mem hv]; omega
    rw [countNew, newEdges_empty, card_empty, zero_add]
    · refine ih _ _ (by omega) hl.of_cons fun x hx => mem_erase.mpr ⟨?_, hsub x (by simp [hx])⟩
      rintro rfl
      exact (List.nodup_cons.mp hl).1 hx
    · intro a b hab ha hb
      exact absurd (card_le_one.mp hc a ha b hb) hab

/-- `G` restricted to `R` is one loop: two neighbours for each vertex, and connected. -/
def IsLoop (G : SimpleGraph V) (R : Finset V) : Prop :=
  (∀ x ∈ R, ∃ a b, a ≠ b ∧ ∀ y, (y ∈ R ∧ G.Adj x y) ↔ (y = a ∨ y = b)) ∧
  (∀ S ⊆ R, S.Nonempty → (∀ x ∈ S, ∀ y ∈ R, G.Adj x y → y ∈ S) → S = R)

lemma countNew_loop (l : List V) : ∀ (G : SimpleGraph V) (R : Finset V), IsLoop G R →
    3 ≤ R.card → l.Nodup → (∀ x, x ∈ l ↔ x ∈ R) → countNew G R l = R.card - 3 := by
  induction l with
  | nil =>
    intro G R _ h3 _ hm
    have : R = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using (hm x).mpr hx
    simp [this] at h3
  | cons v l ih =>
    intro G R hL h3 hl hm
    have hv : v ∈ R := (hm v).mp (by simp)
    have hcard : (R.erase v).card = R.card - 1 := card_erase_of_mem hv
    have hvl : v ∉ l := (List.nodup_cons.mp hl).1
    have hm' : ∀ x, x ∈ l ↔ x ∈ R.erase v := by
      intro x
      rw [mem_erase, ← hm x, List.mem_cons]
      constructor
      · intro h
        exact ⟨fun e => hvl (e ▸ h), Or.inr h⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h2 h1
        · exact h2
    obtain ⟨a, b, hab, hN⟩ := hL.1 v hv
    have ha := (hN a).mpr (Or.inl rfl)
    have hb := (hN b).mpr (Or.inr rfl)
    have hav : a ≠ v := ha.2.ne'
    have hbv : b ≠ v := hb.2.ne'
    have nb : ∀ y, y ∈ R.erase v → G.Adj v y → y = a ∨ y = b := fun y hy h =>
      (hN y).mp ⟨(mem_erase.mp hy).2, h⟩
    have haR : a ∈ R.erase v := mem_erase.mpr ⟨hav, ha.1⟩
    have hbR : b ∈ R.erase v := mem_erase.mpr ⟨hbv, hb.1⟩
    -- if the two neighbours are joined, the loop is a triangle
    have tri : G.Adj a b → R.card = 3 := by
      intro h
      have other : ∀ x ∈ R, ∀ p q : V, p ≠ q → p ∈ R → G.Adj x p → q ∈ R → G.Adj x q →
          ∀ y ∈ R, G.Adj x y → y = p ∨ y = q := by
        intro x hx p q hpq hp hxp hq hxq y hy hxy
        obtain ⟨c, d, _, hc⟩ := hL.1 x hx
        have h1 := (hc p).mp ⟨hp, hxp⟩
        have h2 := (hc q).mp ⟨hq, hxq⟩
        have h3' := (hc y).mp ⟨hy, hxy⟩
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3' with rfl | rfl <;>
          simp at hpq ⊢
      have : ({v, a, b} : Finset V) = R := by
        refine hL.2 _ ?_ ⟨v, by simp⟩ ?_
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [hv, ha.1, hb.1]
        · intro x hx y hy hxy
          simp only [mem_insert, mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · exact Or.inr ((hN y).mp ⟨hy, hxy⟩)
          · rcases other x ha.1 v b hbv.symm hv ha.2.symm hb.1 h y hy hxy with e | e
            exacts [Or.inl e, Or.inr (Or.inr e)]
          · rcases other x hb.1 v a hav.symm hv hb.2.symm ha.1 h.symm y hy hxy with e | e
            exacts [Or.inl e, Or.inr (Or.inl e)]
      rw [← this, card_insert_of_notMem (by simp [hav.symm, hbv.symm]),
        card_pair hab]
    by_cases h4 : R.card = 3
    · have hadj : G.Adj a b := by
        obtain ⟨c, d, hcd, hc⟩ := hL.1 a ha.1
        have hsub : ∀ y, y ∈ R → y = v ∨ y = a ∨ y = b := by
          have : ({v, a, b} : Finset V) = R := by
            refine eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              exacts [hv, ha.1, hb.1]
            · rw [h4, card_insert_of_notMem (by simp [hav.symm, hbv.symm]), card_pair hab]
          intro y hy
          simpa [← this] using hy
        have key : ∀ y, (y = c ∨ y = d) → y = v ∨ y = b := by
          intro y hy
          have := (hc y).mpr hy
          rcases hsub y this.1 with h | h | h
          · exact Or.inl h
          · exact absurd h this.2.ne'
          · exact Or.inr h
        have hb' : b = c ∨ b = d := by
          rcases key c (Or.inl rfl) with h1 | h1
          · rcases key d (Or.inr rfl) with h2 | h2
            · exact absurd (h1.trans h2.symm) hcd
            · exact Or.inr h2.symm
          · exact Or.inl h1.symm
        exact ((hc b).mpr hb').2
      rw [countNew, newEdges_empty, card_empty, zero_add,
        countNew_small l _ _ (by omega) hl.of_cons (fun x hx => (hm' x).mp hx), h4]
      intro x y hxy hx hy h1 h2
      rcases nb x hx h1 with rfl | rfl <;> rcases nb y hy h2 with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hxy
    · have hnab : ¬ G.Adj a b := fun h => h4 (tri h)
      have hfa : ∀ x y, (fill G R v).Adj x y ↔
          G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        intro x y
        rw [fill_adj]
        constructor
        · rintro (h | ⟨h1, h2, h3', h5, h6⟩)
          · exact Or.inl h
          · rcases nb x h2 h5 with rfl | rfl <;> rcases nb y h3' h6 with rfl | rfl
            · exact absurd rfl h1
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd rfl h1
        · rintro (h | ⟨e1, e2⟩ | ⟨e1, e2⟩)
          · exact Or.inl h
          · subst e1 e2
            exact Or.inr ⟨hab, haR, hbR, ha.2, hb.2⟩
          · subst e1 e2
            exact Or.inr ⟨hab.symm, hbR, haR, hb.2, ha.2⟩
      have hone : newEdges G R v = {s(a, b)} := by
        ext z
        refine Sym2.ind (fun x y => ?_) z
        · 
          simp only [newEdges, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            mem_singleton, hfa, Sym2.eq_iff]
          constructor
          · rintro ⟨h | h, hn⟩
            · exact absurd h hn
            · exact h
          · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
            · subst e1 e2
              exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hnab⟩
            · subst e1 e2
              exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), fun h => hnab h.symm⟩
      -- the neighbours `p`, `q` of `v`: `p` now sees `q` instead of `v`
      have end_ : ∀ p q : V, p ≠ q → p ∈ R → q ∈ R → q ≠ v → G.Adj v p → ¬ G.Adj p q →
          (∀ y, (fill G R v).Adj p y ↔ G.Adj p y ∨ y = q) →
          ∃ c d, c ≠ d ∧ ∀ y, (y ∈ R.erase v ∧ (fill G R v).Adj p y) ↔ (y = c ∨ y = d) := by
        intro p q hpq hp hq hqv hvp hnpq hf
        obtain ⟨c, d, hcd, hc⟩ := hL.1 p hp
        have hvc := (hc v).mp ⟨hv, hvp.symm⟩
        have main : ∀ o, o ≠ v → (∀ y, (y ∈ R ∧ G.Adj p y) ↔ (y = v ∨ y = o)) →
            ∃ c d, c ≠ d ∧ ∀ y, (y ∈ R.erase v ∧ (fill G R v).Adj p y) ↔ (y = c ∨ y = d) := by
          intro o hov ho
          have hoo := (ho o).mpr (Or.inr rfl)
          have hoq : o ≠ q := fun e => hnpq (e ▸ hoo.2)
          refine ⟨o, q, hoq, fun y => ?_⟩
          rw [mem_erase, hf]
          constructor
          · rintro ⟨⟨hyv, hyR⟩, h | h⟩
            · rcases (ho y).mp ⟨hyR, h⟩ with e | e
              · exact absurd e hyv
              · exact Or.inl e
            · exact Or.inr h
          · rintro (e | e)
            · subst y
              exact ⟨⟨hov, hoo.1⟩, Or.inl hoo.2⟩
            · subst y
              exact ⟨⟨hqv, hq⟩, Or.inr rfl⟩
        rcases hvc with e | e
        · refine main d (fun h => hcd (e.symm.trans h.symm)) fun y => ?_
          rw [e]; exact hc y
        · refine main c (fun h => hcd (h.trans e)) fun y => ?_
          rw [e, or_comm]; exact hc y
      have hL' : IsLoop (fill G R v) (R.erase v) := by
        constructor
        · intro x hx
          by_cases hxa : x = a
          · subst x
            refine end_ a b hab ha.1 hb.1 hbv ha.2 hnab fun y => ?_
            rw [hfa]
            constructor
            · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
              exacts [Or.inl h, Or.inr h, absurd h hab]
            · rintro (h | h)
              exacts [Or.inl h, Or.inr (Or.inl ⟨rfl, h⟩)]
          by_cases hxb : x = b
          · subst x
            refine end_ b a hab.symm hb.1 ha.1 hav hb.2 (fun h => hnab h.symm) fun y => ?_
            rw [hfa]
            constructor
            · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
              exacts [Or.inl h, absurd h hxa, Or.inr h]
            · rintro (h | h)
              exacts [Or.inl h, Or.inr (Or.inr ⟨rfl, h⟩)]
          · have hxR := (mem_erase.mp hx).2
            obtain ⟨c, d, hcd, hc⟩ := hL.1 x hxR
            have hxv : ¬ G.Adj x v := fun h => by
              rcases (hN x).mp ⟨hxR, h.symm⟩ with e | e
              exacts [hxa e, hxb e]
            refine ⟨c, d, hcd, fun y => ?_⟩
            rw [mem_erase, hfa, ← hc y]
            constructor
            · rintro ⟨⟨_, hyR⟩, h | ⟨h, _⟩ | ⟨h, _⟩⟩
              exacts [⟨hyR, h⟩, absurd h hxa, absurd h hxb]
            · rintro ⟨hyR, h⟩
              exact ⟨⟨fun e => hxv (e ▸ h), hyR⟩, Or.inl h⟩
        · intro S hS hne hclosed
          have hSR : ∀ x ∈ S, x ∈ R ∧ x ≠ v := fun x hx =>
            ⟨(mem_erase.mp (hS hx)).2, (mem_erase.mp (hS hx)).1⟩
          have hiff : a ∈ S ↔ b ∈ S := by
            constructor
            · intro h
              exact hclosed a h b hbR ((hfa a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
            · intro h
              exact hclosed b h a haR ((hfa b a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          have step : ∀ x ∈ S, ∀ y ∈ R, y ≠ v → G.Adj x y → y ∈ S := fun x hx y hy hyv h =>
            hclosed x hx y (mem_erase.mpr ⟨hyv, hy⟩) ((hfa x y).mpr (Or.inl h))
          by_cases haS : a ∈ S
          · have : insert v S = R := by
              refine hL.2 _ ?_ ⟨v, by simp⟩ ?_
              · intro x hx
                rcases mem_insert.mp hx with rfl | hx
                exacts [hv, (hSR x hx).1]
              · intro x hx y hy h
                rcases mem_insert.mp hx with rfl | hx
                · rcases (hN y).mp ⟨hy, h⟩ with rfl | rfl
                  exacts [mem_insert_of_mem haS, mem_insert_of_mem (hiff.mp haS)]
                · by_cases hyv : y = v
                  · simp [hyv]
                  · exact mem_insert_of_mem (step x hx y hy hyv h)
            rw [← this, erase_insert fun h => (hSR v h).2 rfl]
          · have : S = R := by
              refine hL.2 _ (fun x hx => (hSR x hx).1) hne fun x hx y hy h => ?_
              refine step x hx y hy (fun e => ?_) h
              subst e
              rcases (hN x).mp ⟨(hSR x hx).1, h.symm⟩ with e | e
              · exact haS (e ▸ hx)
              · exact haS (hiff.mpr (e ▸ hx))
            exact absurd rfl (hSR v (this ▸ hv)).2
      rw [countNew, hone, card_singleton,
        ih _ _ hL' (by omega) hl.of_cons hm', hcard]
      omega

end Elim

open Fin.NatCast in
/-- `a-loop-in-every-order` -/
theorem a_loop_in_every_order (n : ℕ) (hn : 3 ≤ n) (l : List (Fin n)) (hl : l.Nodup)
    (hm : ∀ x, x ∈ l) :
    countNew (SimpleGraph.cycleGraph n) univ l = n - 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have adj : ∀ x y : Fin (k + 3), (SimpleGraph.cycleGraph (k + 3)).Adj x y ↔
      (y = x + 1 ∨ y = x - 1) := by
    intro x y
    rw [SimpleGraph.cycleGraph_adj, or_comm, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      eq_sub_iff_add_eq, eq_comm (a := x) (b := y + 1)]
  have two : (1 : Fin (k + 3)) + 1 ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < k + 3 by omega)] at this
  have hL : IsLoop (SimpleGraph.cycleGraph (k + 3)) univ := by
    constructor
    · intro x _
      refine ⟨x + 1, x - 1, fun h => two ?_, fun y => by simp [adj]⟩
      rw [eq_sub_iff_add_eq, add_assoc] at h
      exact add_left_cancel (h.trans (add_zero x).symm)
    · intro S _ ⟨x, hx⟩ hc
      have all : ∀ m : ℕ, x + (m : Fin (k + 3)) ∈ S := by
        intro m
        induction m with
        | zero => simpa using hx
        | succ m ih =>
          rw [Nat.cast_succ, ← add_assoc]
          exact hc _ ih _ (mem_univ _) ((adj _ _).mpr (Or.inl rfl))
      refine eq_univ_of_forall fun y => ?_
      have := all (y - x).val
      rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
  have := countNew_loop l _ _ hL (by simp) hl (fun x => by simp [hm x])
  simpa using this

/-! ### Timetable -/

section Timetable

variable {n : ℕ} (d : Fin n → Fin n → ℝ)

/-- The total length of a walk, given as the list of its vertices. -/
def len : List (Fin n) → ℝ
  | a :: b :: l => d a b + len (b :: l)
  | _ => 0

/-- Consecutive vertices are pairs of `R`. -/
def Walk (R : Set (Fin n × Fin n)) : List (Fin n) → Prop
  | a :: b :: l => (a, b) ∈ R ∧ Walk R (b :: l)
  | _ => True

lemma len_split (v : Fin n) (Y : List (Fin n)) : ∀ X : List (Fin n),
    len d (X ++ v :: Y) = len d (X ++ [v]) + len d (v :: Y)
  | [] => by simp [len]
  | [a] => by simp [len]
  | a :: b :: X => by
      have := len_split v Y (b :: X)
      simp only [List.cons_append, len] at this ⊢
      rw [this]; ring

lemma walk_split (R : Set (Fin n × Fin n)) (v : Fin n) (Y : List (Fin n)) :
    ∀ X : List (Fin n), Walk R (X ++ v :: Y) ↔ Walk R (X ++ [v]) ∧ Walk R (v :: Y)
  | [] => by simp [Walk]
  | [a] => by simp [Walk]
  | a :: b :: X => by
      have := walk_split R v Y (b :: X)
      simp only [List.cons_append, Walk] at this ⊢
      rw [this, and_assoc]

lemma dup_split : ∀ L : List (Fin n), ¬ L.Nodup →
    ∃ v A B C, L = A ++ v :: (B ++ v :: C)
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
      by_cases ha : a ∈ l
      · obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
        exact ⟨a, [], B, C, rfl⟩
      · obtain ⟨v, A, B, C, rfl⟩ := dup_split l fun hl => h (List.nodup_cons.mpr ⟨ha, hl⟩)
        exact ⟨v, a :: A, B, C, rfl⟩

lemma telescope (R : Set (Fin n × Fin n)) (x : Fin n → ℝ)
    (hx : ∀ i j, (i, j) ∈ R → x j - x i ≤ d i j) :
    ∀ (l : List (Fin n)) (a b : Fin n), Walk R (a :: l) → (a :: l).getLast? = some b →
      x b - x a ≤ len d (a :: l)
  | [], a, b, _, h => by
      simp at h; subst h; simp [len]
  | c :: l, a, b, hw, h => by
      have h1 := hx a c hw.1
      have h2 := telescope R x hx l c b hw.2 (by simpa using h)
      simp only [len]; linarith

/-- `timetable` -/
theorem timetable (hn : 1 ≤ n) (R : Set (Fin n × Fin n)) (hR : ∀ p ∈ R, p.1 ≠ p.2) :
    (∃ x : Fin n → ℝ, ∀ i j, (i, j) ∈ R → x j - x i ≤ d i j) ↔
    (∀ (a : Fin n) (l : List (Fin n)), Walk R (a :: l) → (a :: l).getLast? = some a →
      0 ≤ len d (a :: l)) := by
  classical
  constructor
  · rintro ⟨x, hx⟩ a l hw hl
    simpa using telescope d R x hx l a a hw hl
  · intro hcyc
    have short : ∀ (k : ℕ) (L : List (Fin n)), L.length = k → L ≠ [] → Walk R L →
        ∃ L' : List (Fin n), L' ≠ [] ∧ Walk R L' ∧ L'.length ≤ n ∧
          L'.getLast? = L.getLast? ∧ len d L' ≤ len d L := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro L hk hne hw
        by_cases hlen : L.length ≤ n
        · exact ⟨L, hne, hw, hlen, rfl, le_rfl⟩
        have hnd : ¬ L.Nodup := fun h => hlen (by simpa using h.length_le_card)
        obtain ⟨v, A, B, C, rfl⟩ := dup_split L hnd
        rw [walk_split] at hw
        obtain ⟨hA, hrest⟩ := hw
        have hrest' : Walk R ((v :: B) ++ v :: C) := hrest
        rw [walk_split] at hrest'
        have hcut : Walk R (A ++ v :: C) := (walk_split R v C A).mpr ⟨hA, hrest'.2⟩
        have hc : 0 ≤ len d (v :: (B ++ [v])) :=
          hcyc v (B ++ [v]) hrest'.1 (by
            rw [← List.cons_append, List.getLast?_concat])
        have hle : len d (A ++ v :: C) ≤ len d (A ++ v :: (B ++ v :: C)) := by
          have e : len d (v :: (B ++ v :: C))
              = len d (v :: (B ++ [v])) + len d (v :: C) := len_split d v C (v :: B)
          rw [len_split d v C A, len_split d v (B ++ v :: C) A, e]
          linarith
        have hlast : (A ++ v :: C).getLast? = (A ++ v :: (B ++ v :: C)).getLast? := by
          have : A ++ v :: (B ++ v :: C) = (A ++ v :: B) ++ (v :: C) := by simp
          rw [this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        obtain ⟨L', h1, h2, h3, h4, h5⟩ := ih (A ++ v :: C).length
          (by subst hk; simp) _ rfl (by simp) hcut
        exact ⟨L', h1, h2, h3, h4.trans hlast, h5.trans hle⟩
    -- the shortest walk that ends at `j`
    have fin : {L : List (Fin n) | L.length ≤ n}.Finite := List.finite_length_le _ _
    let T : Fin n → Finset (List (Fin n)) := fun j =>
      fin.toFinset.filter fun L => Walk R L ∧ L.getLast? = some j
    have hT : ∀ j, ((T j).image (len d)).Nonempty := fun j => by
      refine Nonempty.image ⟨[j], ?_⟩ _
      simp [T, Walk, hn]
    let x : Fin n → ℝ := fun j => ((T j).image (len d)).min' (hT j)
    refine ⟨x, fun i j hij => ?_⟩
    obtain ⟨L, hL, hLx⟩ := mem_image.mp (((T i).image (len d)).min'_mem (hT i))
    simp only [T, mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hL
    obtain ⟨_, hw, hlast⟩ := hL
    obtain ⟨X, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    have hw2 : Walk R (X ++ i :: [j]) := (walk_split R i [j] X).mpr ⟨hw, ⟨hij, trivial⟩⟩
    have hlen2 : len d (X ++ i :: [j]) = x i + d i j := by
      rw [len_split, hLx]; simp [x, len]
    obtain ⟨L', h1, h2, h3, h4, h5⟩ := short _ (X ++ i :: [j]) rfl (by simp) hw2
    have hmem : len d L' ∈ (T j).image (len d) := by
      refine mem_image_of_mem _ ?_
      simp only [T, mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      refine ⟨h3, h2, h4.trans ?_⟩
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
    have : x j ≤ len d L' := min'_le _ _ hmem
    linarith

end Timetable

/-! ### Sum of two roots -/

/-- `sum-of-two-roots` -/
theorem sum_of_two_roots (x : ℝ) (hx : x = Real.sqrt 2 + (3 : ℝ) ^ ((1 : ℝ) / 3)) :
    (x ^ 3 + 6 * x - 3) ^ 2 = 2 * (3 * x ^ 2 + 2) ^ 2 := by
  set y := Real.sqrt 2 with hy
  set z := (3 : ℝ) ^ ((1 : ℝ) / 3) with hz
  have y2 : y ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have z3 : z ^ 3 = 3 := by
    rw [hz, one_div]
    exact Real.rpow_inv_natCast_pow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℕ) ≠ 0)
  have key : x ^ 3 + 6 * x - 3 = (3 * x ^ 2 + 2) * y := by
    have h : (x - y) ^ 3 = 3 := by rw [hx]; ring_nf; ring_nf at z3; exact z3
    linear_combination h + (y - 3 * x) * y2
  rw [key, mul_pow, y2]; ring

/-! ### A positive root -/

/-- `a-positive-root` -/
theorem a_positive_root (p q : ℝ) :
    ((∀ x : ℝ, 0 ≤ x ^ 2 + p * x + q) ↔ p ^ 2 ≤ 4 * q) ∧
    ((∃ x : ℝ, 0 < x ∧ x ^ 2 + p * x + q = 0) ↔ q < 0 ∨ (p < 0 ∧ 4 * q ≤ p ^ 2)) := by
  constructor
  · constructor
    · intro h
      have := h (-p / 2)
      nlinarith
    · intro h x
      nlinarith [sq_nonneg (x + p / 2)]
  · constructor
    · rintro ⟨x, hx, h⟩
      rcases lt_or_ge q 0 with hq | hq
      · exact Or.inl hq
      refine Or.inr ⟨?_, by nlinarith [sq_nonneg (2 * x + p)]⟩
      by_contra hp
      have hp' : 0 ≤ p := not_lt.mp hp
      nlinarith [mul_nonneg hp' hx.le, mul_pos hx hx]
    · intro h
      have hD : 0 ≤ p ^ 2 - 4 * q := by
        rcases h with h | h
        · nlinarith [sq_nonneg p]
        · linarith [h.2]
      have hs := Real.sq_sqrt hD
      have hs0 := Real.sqrt_nonneg (p ^ 2 - 4 * q)
      refine ⟨(-p + Real.sqrt (p ^ 2 - 4 * q)) / 2, ?_, by nlinarith⟩
      rcases h with h | h
      · have : p < Real.sqrt (p ^ 2 - 4 * q) := by
          nlinarith [abs_nonneg p, le_abs_self p, sq_abs p]
        linarith
      · linarith [h.1]

end Arche.Lessons.Claims.P3082B10
