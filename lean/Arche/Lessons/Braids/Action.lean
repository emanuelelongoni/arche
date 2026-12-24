import Arche.Lessons.Braids.Combing

namespace Arche.Lessons.Braids.Action
open Pointwise Combing

/-- The homomorphism `B_k → B_n` with `σ_i ↦ σ_i`, for `k ≤ n`. -/
def incl {k n : ℕ} (h : k ≤ n) : Braid k →* Braid n :=
  lift (fun i => σ ⟨i.val, by omega⟩) (fun _ _ h => σ_far _ _ h) (fun _ _ h => σ_near _ _ h)

@[simp] lemma incl_σ {k n : ℕ} (h : k ≤ n) (i : Fin (k - 1)) :
    incl h (σ i) = σ ⟨i.val, by omega⟩ := lift_σ ..

lemma incl_incl {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) (b : Braid k) :
    incl h' (incl h b) = incl (h.trans h') b :=
  DFunLike.congr_fun (hom_ext (φ := (incl h').comp (incl h)) fun i => by simp) b

lemma incl_self {n : ℕ} (b : Braid n) : incl le_rfl b = b :=
  DFunLike.congr_fun (hom_ext (φ := incl le_rfl) (ψ := .id _) fun i => by simp) b

lemma e_incl {k n : ℕ} (h : k ≤ n) (b : Braid k) : e (incl h b) = e b := by
  have : (eHom n).comp (incl h) = eHom k := hom_ext fun i => by simp [eHom]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this b)

/-- The inclusion of the free groups. -/
def emb {k n : ℕ} (h : k ≤ n) : FreeGroup (Fin k) →* FreeGroup (Fin n) :=
  FreeGroup.map (Fin.castLE h)

lemma emb_X {k n : ℕ} (h : k ≤ n) {j : ℕ} (hj : j < k) : emb h (X k j) = X n j := by
  simp [X, hj, hj.trans_le h, emb]

lemma emb_injective {k n : ℕ} (h : k ≤ n) : Function.Injective (emb h) :=
  FreeGroup.map_injective (Fin.castLE_injective h)

/-- The action of `γ` on `F_k` is the restriction of the action of its image in `B_n`. -/
lemma act_incl {k n : ℕ} (h : k ≤ n) (b : Braid k) (w : FreeGroup (Fin k)) :
    act n (incl h b) (emb h w) = emb h (act k b w) := by
  have gen : ∀ (i : Fin (k - 1)) (w : FreeGroup (Fin k)),
      act n (incl h (σ i)) (emb h w) = emb h (act k (σ i) w) := by
    intro i w
    have : ((act n (incl h (σ i))).toMonoidHom).comp (emb h) =
        (emb h).comp (act k (σ i)).toMonoidHom := by
      apply free_ext
      intro j hj
      change act n (incl h (σ i)) (emb h (X k j)) = emb h (act k (σ i) (X k j))
      rw [emb_X h hj, incl_σ, act_σ, act_σ, sAut_X, sAut_X]
      have h1 : i.val < k := by omega
      have h2 : i.val + 1 < k := by omega
      split_ifs <;> simp [emb_X h, h1, h2, hj]
    exact DFunLike.congr_fun this w
  induction b using braid_induction generalizing w with
  | one => simp
  | gen i => exact gen i w
  | inv i =>
    rw [map_inv, map_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, gen,
      ← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  | mul a b ha hb => simp only [map_mul, MulAut.mul_apply, ha, hb]

/-- Different generators are not conjugate. -/
lemma gen_conj {α : Type*} {a b : α} (h : IsConj (FreeGroup.of a) (.of b)) : a = b := by
  classical
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  let e : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift fun x => if x = a then .ofAdd 1 else 1
  have := congrArg e hc
  rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left] at this
  by_contra hne
  simp [e, Ne.symm hne] at this

/-- The permutation of a braid that acts trivially is `1`. -/
lemma p_of_act {n : ℕ} {b : Braid n} (h : ∀ i, act n b (.of i) = .of i) : p n b = 1 :=
  Equiv.ext fun i => gen_conj (by have := act_conj b i; rwa [h i] at this)

lemma trivial_small {n : ℕ} (hn : n ≤ 1) (b : Braid n) : b = 1 := by
  have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.2; omega⟩
  induction b using braid_induction with
  | one => rfl
  | gen i => exact isEmptyElim i
  | inv i => exact isEmptyElim i
  | mul a b ha hb => rw [ha, hb, one_mul]

/-- The group `B'` is the image of the braid group with one strand less. -/
lemma B'_range (m : ℕ) : B' (m + 1) = (incl (Nat.le_succ m)).range := by
  apply le_antisymm
  · rw [B', Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨σ ⟨i, by omega⟩, by simp⟩
  · rintro _ ⟨b, rfl⟩
    induction b using braid_induction with
    | one => rw [map_one]; exact one_mem _
    | gen i => exact Subgroup.subset_closure ⟨⟨i, by omega⟩, by simp; omega, by simp⟩
    | inv i =>
      rw [map_inv]
      exact inv_mem (Subgroup.subset_closure ⟨⟨i, by omega⟩, by simp; omega, by simp⟩)
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

/-- Step 1. Part (a). -/
theorem faithful (n : ℕ) (b : Braid n) (h : ∀ i, act n b (.of i) = .of i) : b = 1 := by
  induction n with
  | zero => exact trivial_small (by omega) b
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact trivial_small (by omega) b
    have hn : 2 ≤ m + 1 := by omega
    have hD : b ∈ D (m + 1) hn := by rw [mem_D, p_of_act h]; rfl
    obtain ⟨u, hu, b', hb', rfl⟩ : b ∈ (U (m + 1) : Set (Braid (m + 1))) * (B' (m + 1) : Set (Braid (m + 1))) := by
      rw [← (combing (m + 1) hn).1.1]; exact hD
    simp only at h
    have hl : X (m + 1) (m + 1 - 1) = .of ⟨m, by omega⟩ := X_val ⟨m, by omega⟩
    have fixb := B'_fix hb'
    -- `u` fixes the last generator
    have fixu : act (m + 1) u (.of ⟨m, by omega⟩) = .of ⟨m, by omega⟩ := by
      have := h ⟨m, by omega⟩
      rwa [map_mul, MulAut.mul_apply, ← hl, fixb, hl] at this
    have u1 : u = 1 := (combing (m + 1) hn).2.2.2 u hu fixu
    subst u1
    change ∀ i, act (m + 1) (1 * b') (.of i) = .of i at h
    change 1 * b' = 1
    rw [one_mul] at h ⊢
    rw [SetLike.mem_coe, B'_range] at hb'
    obtain ⟨c, rfl⟩ := hb'
    rw [ih c fun i => emb_injective (Nat.le_succ m) ?_, map_one]
    rw [← act_incl]
    simpa [emb] using h (Fin.castLE (Nat.le_succ m) i)

lemma act_injective (n : ℕ) : Function.Injective (act n) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  exact faithful n b fun i => by rw [hb]; rfl

/-- Step 2. Part (b), for any number of strands. -/
theorem incl_injective {k n : ℕ} (h : k ≤ n) : Function.Injective (incl h) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  refine faithful k b fun i => emb_injective h ?_
  rw [← act_incl, hb]; simp

/-! ### Step 3 -/

/-- The image of the permutation under the inclusion. -/
lemma p_incl {k n : ℕ} (h : k ≤ n) (b : Braid k) (i : Fin k) :
    p n (incl h b) (Fin.castLE h i) = Fin.castLE h (p k b i) := by
  have := act_conj (incl h b) (Fin.castLE h i)
  have e : act n (incl h b) (.of (Fin.castLE h i)) = emb h (act k b (.of i)) := by
    rw [← act_incl]; simp [emb]
  rw [e] at this
  refine gen_conj (this.trans ?_)
  have := (emb h).map_isConj (act_conj b i)
  simpa [emb] using this.symm

lemma pure_incl {m : ℕ} (b : Braid m) : incl (Nat.le_succ m) b ∈ pure (m + 1) ↔ b ∈ pure m := by
  rw [pure, pure, MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    ext i
    have := p_incl (Nat.le_succ m) b i
    rw [h] at this
    exact (congrArg Fin.val this).symm
  · intro h
    have key : ∀ i : Fin m, p (m + 1) (incl (Nat.le_succ m) b) (Fin.castLE (Nat.le_succ m) i) =
        Fin.castLE (Nat.le_succ m) i := fun i => by rw [p_incl, h]; rfl
    refine Equiv.ext fun x => ?_
    by_cases hx : x.val < m
    · exact key ⟨x, hx⟩
    · -- the last strand has no other place left
      by_contra hne
      have hlt : (p (m + 1) (incl (Nat.le_succ m) b) x).val < m := by
        have : (p (m + 1) (incl (Nat.le_succ m) b) x).val ≠ x.val := fun e => hne (Fin.ext e)
        omega
      have := (p (m + 1) (incl (Nat.le_succ m) b)).injective (key ⟨_, hlt⟩)
      exact hne (Fin.ext (congrArg Fin.val this))

/-- The elements `A_k` are pure. -/
lemma U_pure {n : ℕ} : U n ≤ pure n := by
  rw [U, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  have sq : p n (g n k ^ 2) = 1 := by
    rw [g_val, map_pow, p_σ, s, pow_two, Equiv.swap_mul_self]
  rw [SetLike.mem_coe, pure, MonoidHom.mem_ker]
  simp [A, sq]

/-- `P_{m+1} = U · P_m`. -/
lemma pure_split {m : ℕ} (hm : 1 ≤ m) (b : Braid (m + 1)) :
    b ∈ pure (m + 1) ↔ ∃ u ∈ U (m + 1), ∃ c ∈ pure m, u * incl (Nat.le_succ m) c = b := by
  have hn : 2 ≤ m + 1 := by omega
  constructor
  · intro hb
    have hD : b ∈ D (m + 1) hn := by rw [mem_D, MonoidHom.mem_ker.1 hb]; rfl
    obtain ⟨u, hu, b', hb', rfl⟩ : b ∈ (U (m + 1) : Set (Braid (m + 1))) * (B' (m + 1) : Set (Braid (m + 1))) := by
      rw [← (combing (m + 1) hn).1.1]; exact hD
    rw [SetLike.mem_coe, B'_range] at hb'
    obtain ⟨c, rfl⟩ := hb'
    refine ⟨u, hu, c, ?_, rfl⟩
    rw [← pure_incl]
    exact (Subgroup.mul_mem_cancel_left _ (U_pure hu)).1 hb
  · rintro ⟨u, hu, c, hc, rfl⟩
    exact mul_mem (U_pure hu) ((pure_incl c).2 hc)

/-- The braid of a word. The letter `(i, true)` is `σ_i` and `(i, false)` is its inverse. -/
def ofWord {n : ℕ} (w : List (Fin (n - 1) × Bool)) : Braid n :=
  (w.map fun x => if x.2 then σ x.1 else (σ x.1)⁻¹).prod

/-- The effect of a word on the free group: the automorphisms `s_i` and their inverses are applied
one after the other. -/
def effect {n : ℕ} (w : List (Fin (n - 1) × Bool)) (x : FreeGroup (Fin n)) : FreeGroup (Fin n) :=
  w.foldr (fun l y => if l.2 then sHom l.1 y else sInv l.1 y) x

lemma effect_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) (x : FreeGroup (Fin n)) :
    effect w x = act n (ofWord w) x := by
  induction w with
  | nil => simp [effect, ofWord]
  | cons l w ih =>
    have e : ofWord (l :: w) = (if l.2 then σ l.1 else (σ l.1)⁻¹) * ofWord w := by simp [ofWord]
    rw [e, map_mul, MulAut.mul_apply, ← ih]
    obtain ⟨i, b⟩ := l
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, act_σ]; rfl
    · simp only [↓reduceIte, act_σ]; rfl

/-- `grp.braids.action.proof`. -/
theorem action (n : ℕ) (hn : 1 ≤ n) :
    -- (a) and the solution of the word problem
    ((∀ b : Braid n, (∀ i, act n b (.of i) = .of i) → b = 1) ∧
      Nonempty (Braid n ≃* (act n).range) ∧
      ∀ w w' : List (Fin (n - 1) × Bool),
        ofWord w = ofWord w' ↔ ∀ i, effect w (.of i) = effect w' (.of i)) ∧
    -- (b)
    (2 ≤ n → ∃ f : Braid (n - 1) →* Braid n, (∀ i : Fin (n - 1 - 1), f (σ i) = σ ⟨i, by omega⟩) ∧
      Function.Injective f) ∧
    -- (c)
    ∃ N : ℕ → Subgroup (Braid n), N n = pure n ∧ N 1 = ⊥ ∧
      (∀ k, 1 ≤ k → k < n → N k ≤ N (k + 1)) ∧
      (∀ k, 1 ≤ k → k ≤ n → Nonempty (pure k ≃* N k)) ∧
      ∀ k, 2 ≤ k → k ≤ n → ∃ V : Subgroup (Braid n), V ≤ N k ∧ (V.subgroupOf (N k)).Normal ∧
        Nonempty (FreeGroup (Fin (k - 1)) ≃* V) ∧ V ⊓ N (k - 1) = ⊥ ∧
        (N k : Set (Braid n)) = (V : Set (Braid n)) * (N (k - 1) : Set (Braid n)) := by
  refine ⟨⟨faithful n, ⟨MonoidHom.ofInjective (act_injective n)⟩, fun w w' => ?_⟩,
    fun _ => ⟨incl (by omega), fun i => incl_σ _ i, incl_injective _⟩, ?_⟩
  · simp only [effect_eq]
    refine ⟨fun h _ => by rw [h], fun h => act_injective n ?_⟩
    exact aut_ext fun j hj => by simpa [X, hj] using h ⟨j, hj⟩
  let N : ℕ → Subgroup (Braid n) := fun k =>
    if h : k ≤ n then (pure k).map (incl h) else ⊥
  have hN : ∀ k (h : k ≤ n), N k = (pure k).map (incl h) := fun k h => dite_eq_left h
  have step : ∀ m (h : m + 1 ≤ n), N m = ((pure m).map (incl (Nat.le_succ m))).map (incl h) := by
    intro m h
    rw [hN m (by omega), Subgroup.map_map]
    congr 1
    exact MonoidHom.ext fun b => (incl_incl (Nat.le_succ m) h b).symm
  refine ⟨N, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN n le_rfl]
    have : incl (le_refl n) = MonoidHom.id _ := MonoidHom.ext incl_self
    rw [this, Subgroup.map_id]
  · rw [hN 1 hn, eq_bot_iff]
    rintro _ ⟨b, _, rfl⟩
    rw [trivial_small le_rfl b, map_one]; exact one_mem _
  · intro k _ h
    rw [step k h, hN (k + 1) h]
    refine Subgroup.map_mono ?_
    rintro _ ⟨b, hb, rfl⟩
    exact (pure_incl b).2 hb
  · intro k _ h
    rw [hN k h]
    exact ⟨Subgroup.equivMapOfInjective _ _ (incl_injective h)⟩
  · intro k h2 h
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨⟨-, -, nor, bot⟩, ⟨f, -⟩, -⟩ := combing (m + 1) h2
    have inj := incl_injective h
    refine ⟨(U (m + 1)).map (incl h), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hN _ h]; exact Subgroup.map_mono U_pure
    · -- `U` is normalized by `D`, which contains the pure braids
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (U_le_D h2)] at nor
      rw [hN _ h, Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_mono U_pure)]
      have : pure (m + 1) ≤ D (m + 1) h2 := fun b hb => by
        rw [mem_D, MonoidHom.mem_ker.1 hb]; rfl
      exact (Subgroup.map_mono (this.trans nor)).trans (Subgroup.le_normalizer_map _)
    · exact ⟨f.trans (Subgroup.equivMapOfInjective _ _ inj)⟩
    · change _ ⊓ N m = ⊥
      rw [step m h, ← Subgroup.map_inf _ _ _ inj]
      have : U (m + 1) ⊓ (pure m).map (incl (Nat.le_succ m)) = ⊥ := by
        rw [eq_bot_iff, ← bot, B'_range]
        exact inf_le_inf_left _ (Subgroup.map_le_range _ _)
      rw [this, Subgroup.map_bot]
    · change (N (m + 1) : Set (Braid n)) = _ * (N m : Set (Braid n))
      rw [step m h, hN _ h]
      ext b
      rw [SetLike.mem_coe, Subgroup.mem_map, Set.mem_mul]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, hu, c, hc, rfl⟩ := (pure_split (by omega) x).1 hx
        exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, (map_mul _ _ _).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u * incl (Nat.le_succ m) c, (pure_split (by omega) _).2 ⟨u, hu, c, hc, rfl⟩,
          map_mul _ _ _⟩

end Arche.Lessons.Braids.Action
