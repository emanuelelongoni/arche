import Mathlib

namespace Arche.Lessons.CertFour.LinEuclidean.Monomial
open Matrix

variable {n : ℕ} {F : Type*} [Field F]

/-- Exactly one non-zero entry in each row and exactly one in each column. -/
def IsMonomial (A : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i, ∃! j, A i j ≠ 0) ∧ ∀ j, ∃! i, A i j ≠ 0

/-- The diagonal matrix with non-zero entries `t₁, …, tₙ`. -/
def D : (Fin n → Fˣ) →* GL (Fin n) F where
  toFun t := ⟨diagonal fun i => (t i : F), diagonal fun i => ((t i)⁻¹ : Fˣ),
    by rw [diagonal_mul_diagonal]; simp, by rw [diagonal_mul_diagonal]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' s t := Units.ext (by simp [diagonal_mul_diagonal])

/-- The matrix of `e_j ↦ e_{w(j)}`. -/
def pm (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) F := .of fun i j => if i = w j then 1 else 0

lemma pm_mul (w v : Equiv.Perm (Fin n)) : (pm w * pm v : Matrix _ _ F) = pm (w * v) := by
  ext i j; by_cases h : i = w (v j) <;> simp [pm, Matrix.mul_apply, h]

lemma pm_one : (pm 1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j; by_cases h : i = j <;> simp [pm, Matrix.one_apply, h]

/-- The permutation matrices `P_w`. -/
def P : Equiv.Perm (Fin n) →* GL (Fin n) F where
  toFun w := ⟨pm w, pm w⁻¹, by rw [pm_mul, mul_inv_cancel, pm_one],
    by rw [pm_mul, inv_mul_cancel, pm_one]⟩
  map_one' := Units.ext pm_one
  map_mul' w v := Units.ext (pm_mul w v).symm

/-- The diagonal subgroup `T` of `GL_n(F)`. -/
def T (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) := (D (n := n) (F := F)).range

/-- The group `W` of permutation matrices. -/
def W (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) := (P (n := n) (F := F)).range

lemma D_apply (t : Fin n → Fˣ) (i j : Fin n) : (D t).1 i j = if i = j then (t i : F) else 0 :=
  diagonal_apply ..

lemma DP_apply (t : Fin n → Fˣ) (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (D t * P w).1 i j = if i = w j then (t i : F) else 0 := by
  change (diagonal (fun i => (t i : F)) * pm w : Matrix (Fin n) (Fin n) F) i j = _
  rw [diagonal_mul]; simp [pm]

lemma PD_apply (t : Fin n → Fˣ) (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (P w * D t).1 i j = if i = w j then (t j : F) else 0 := by
  change (pm w * diagonal (fun i => (t i : F)) : Matrix (Fin n) (Fin n) F) i j = _
  rw [mul_diagonal]; simp [pm]

/-- An invertible matrix is diagonal exactly when it is in `T`. -/
lemma mem_T (g : GL (Fin n) F) : g ∈ T n F ↔ ∀ i j, i ≠ j → g.1 i j = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ i j h; rw [D_apply, if_neg h]
  · intro h
    have hd : g.1 = diagonal fun i => g.1 i i := by
      ext i j; rw [diagonal_apply]; split_ifs with e
      · rw [e]
      · exact h i j e
    have ne (i : Fin n) : g.1 i i ≠ 0 := by
      have : IsUnit (diagonal fun i => g.1 i i) := hd ▸ g.isUnit
      rw [isUnit_diagonal, Pi.isUnit_iff] at this
      exact (this i).ne_zero
    refine ⟨fun i => Units.mk0 _ (ne i), Units.ext hd.symm⟩

/-- Conjugation by `P_w` permutes the diagonal entries. -/
lemma conj (w : Equiv.Perm (Fin n)) (t : Fin n → Fˣ) :
    P w * D t * (P w)⁻¹ = D (F := F) fun i => t (w⁻¹ i) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext; ext i j
  rw [PD_apply, DP_apply]
  split_ifs with h
  · simp [h]
  · rfl

/-- 1. A monomial matrix sends `e_j` to `d_j e_{w(j)}`, so it is `P_w d = t P_w`. -/
lemma monomial_iff (g : GL (Fin n) F) : IsMonomial g.1 ↔ ∃ t w, g = D t * P w := by
  constructor
  · rintro ⟨hr, hc⟩
    choose w hw hu using hc
    have inj : Function.Injective w := fun j k h => (hr (w j)).unique (hw j) (by rw [h]; exact hw k)
    let v : Equiv.Perm (Fin n) := .ofBijective w (Finite.injective_iff_bijective.1 inj)
    let d : Fin n → Fˣ := fun j => Units.mk0 _ (hw j)
    have e : g = P v * D d := by
      apply Units.ext; ext i j
      rw [PD_apply]
      split_ifs with h
      · rw [h]; rfl
      · by_contra hne; exact h (hu j i hne)
    exact ⟨fun i => d (v⁻¹ i), v, by rw [← conj, e]; group⟩
  · rintro ⟨t, w, rfl⟩
    have ne (i j) : (D t * P w).1 i j ≠ 0 ↔ i = w j := by rw [DP_apply]; simp
    simp only [IsMonomial, ne]
    exact ⟨fun i => ⟨w⁻¹ i, by simp, fun j h => by simp [h]⟩, fun j => ⟨w j, rfl, fun i h => h⟩⟩

lemma dp_mul (t s : Fin n → Fˣ) (w v : Equiv.Perm (Fin n)) :
    D t * P w * (D s * P v) = D (F := F) (t * fun i => s (w⁻¹ i)) * P (w * v) := by
  rw [map_mul, map_mul, ← conj]; group

/-- The set `N` of monomial matrices, a subgroup because `N = TW`. -/
def N (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {g | IsMonomial g.1}
  one_mem' := (monomial_iff 1).2 ⟨1, 1, by simp⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨t, w, rfl⟩ := (monomial_iff g).1 hg
    obtain ⟨s, v, rfl⟩ := (monomial_iff h).1 hh
    exact (monomial_iff _).2 ⟨_, _, dp_mul ..⟩
  inv_mem' := by
    intro g hg
    obtain ⟨t, w, rfl⟩ := (monomial_iff g).1 hg
    refine (monomial_iff _).2 ⟨fun i => t⁻¹ (w⁻¹⁻¹ i), w⁻¹, ?_⟩
    rw [← conj, map_inv, map_inv]; group

lemma mem_N (g : GL (Fin n) F) : g ∈ N n F ↔ ∃ t w, g = D t * P w := monomial_iff g

lemma D_injective : Function.Injective (D (n := n) (F := F)) := fun s t h => by
  funext i; apply Units.ext
  simpa [D_apply] using congrArg (fun g : GL (Fin n) F => g.1 i i) h

lemma P_injective : Function.Injective (P (n := n) (F := F)) := fun w v h => by
  ext1 j
  have := congrArg (fun g : GL (Fin n) F => g.1 (w j) j) h
  change pm w (w j) j = pm v (w j) j at this
  by_contra hne
  simp [pm, hne] at this

/-- A permutation matrix that is diagonal is `1`. -/
lemma T_inf_W : T n F ⊓ W n F = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hT, ⟨w, rfl⟩⟩
  have hT := (mem_T _).1 hT
  have : w = 1 := by
    ext1 j
    by_contra hne
    have := hT (w j) j hne
    change pm w (w j) j = 0 at this
    simp [pm] at this
  rw [this, map_one]; exact Subgroup.mem_bot.2 rfl

lemma T_le_N : T n F ≤ N n F := by
  rintro _ ⟨t, rfl⟩; exact (mem_N _).2 ⟨t, 1, by simp⟩

lemma W_le_N : W n F ≤ N n F := by
  rintro _ ⟨w, rfl⟩; exact (mem_N _).2 ⟨1, w, by simp⟩

/-- `N` normalises `T`: `T` is abelian and `P_w T P_w⁻¹ = T`. -/
lemma conj_mem {g : GL (Fin n) F} (hg : g ∈ N n F) {s : GL (Fin n) F} (hs : s ∈ T n F) :
    g * s * g⁻¹ ∈ T n F := by
  obtain ⟨t, w, rfl⟩ := (mem_N g).1 hg
  obtain ⟨s, rfl⟩ := hs
  refine ⟨t * (fun i => s (w⁻¹ i)) * t⁻¹, ?_⟩
  rw [map_mul, map_mul, ← conj, map_inv]; group

lemma pair_unique {t s : Fin n → Fˣ} {w v : Equiv.Perm (Fin n)}
    (h : D (F := F) t * P w = D s * P v) : t = s ∧ w = v := by
  have e : (D (F := F) s)⁻¹ * D t = P v * (P w)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
  have m : (D (F := F) s)⁻¹ * D t ∈ T n F ⊓ W n F :=
    ⟨⟨s⁻¹ * t, by rw [map_mul, map_inv]⟩, ⟨v * w⁻¹, by rw [e, map_mul, map_inv]⟩⟩
  rw [T_inf_W, Subgroup.mem_bot] at m
  exact ⟨D_injective (inv_mul_eq_one.1 m).symm, P_injective (mul_inv_eq_one.1 (e.symm.trans m)).symm⟩

/-- `Sₙ` permutes the coordinates of `(F*)ⁿ`: `(w · t)ᵢ = t_{w⁻¹(i)}`. -/
def permute (n : ℕ) (F : Type*) [Field F] : Equiv.Perm (Fin n) →* MulAut (Fin n → Fˣ) where
  toFun w :=
    { toFun := fun t i => t (w⁻¹ i)
      invFun := fun t i => t (w i)
      left_inv := fun t => by simp
      right_inv := fun t => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The multiplication map `(t, w) ↦ t P_w` of the semidirect product, that is of the wreath product. -/
def mulMap : (Fin n → Fˣ) ⋊[permute n F] Equiv.Perm (Fin n) →* N n F where
  toFun x := ⟨D x.left * P x.right, (mem_N _).2 ⟨_, _, rfl⟩⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (dp_mul x.left y.left x.right y.right).symm

lemma mulMap_bijective : Function.Bijective (mulMap (n := n) (F := F)) := by
  constructor
  · intro x y h
    obtain ⟨h1, h2⟩ := pair_unique (congrArg Subtype.val h)
    exact SemidirectProduct.ext h1 h2
  · rintro ⟨g, hg⟩
    obtain ⟨t, w, rfl⟩ := (mem_N g).1 hg
    exact ⟨⟨t, w⟩, rfl⟩

lemma card_N [Finite F] : Nat.card (N n F) = (Nat.card F - 1) ^ n * n.factorial := by
  have := Fintype.ofFinite F
  classical
  rw [← Nat.card_congr (Equiv.ofBijective _ mulMap_bijective),
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_perm, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]
  simp

/-- 2. A monomial matrix that is upper triangular is diagonal: its diagonal entries are non-zero, and
each row has only one non-zero entry. -/
lemma upper (g : GL (Fin n) F) :
    (g ∈ N n F ∧ ∀ i j, j < i → g.1 i j = 0) ↔ g ∈ T n F := by
  constructor
  · rintro ⟨hN, hB⟩
    have hdet : g.1.det = ∏ i, g.1 i i := det_of_upperTriangular (fun i j h => hB i j h)
    have ne (i : Fin n) : g.1 i i ≠ 0 := by
      have : g.1.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
      rw [hdet, Finset.prod_ne_zero_iff] at this
      exact this i (Finset.mem_univ i)
    rw [mem_T]
    intro i j hij
    by_contra h
    exact hij ((hN.1 i).unique (ne i) h)
  · intro h
    exact ⟨T_le_N h, fun i j hij => (mem_T g).1 h i j hij.ne'⟩

/-- 3, first step. A non-zero vector on a line carried to itself by all of `T` is a multiple of some
`e_i`, if some element of `F` is neither `0` nor `1`. -/
lemma fixed_line {a : F} (h0 : a ≠ 0) (h1 : a ≠ 1) {v : Fin n → F} (hv : v ≠ 0)
    (h : ∀ t : Fin n → Fˣ, ∃ c : F, (D t).1 *ᵥ v = c • v) : ∃ i, ∀ k, v k ≠ 0 ↔ k = i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨i, fun k => ⟨fun hk => ?_, fun e => e ▸ hi⟩⟩
  by_contra hne
  obtain ⟨c, hc⟩ := h (Function.update 1 i (Units.mk0 a h0))
  have coord (j) : ((Function.update 1 i (Units.mk0 a h0) : Fin n → Fˣ) j : F) * v j = c * v j := by
    have := congrFun hc j
    change (diagonal _ *ᵥ v) j = _ at this
    rwa [mulVec_diagonal] at this
  have ck : c = 1 := by
    have := coord k
    rw [Function.update_of_ne hne, Pi.one_apply, Units.val_one] at this
    exact (mul_right_cancel₀ hk this).symm
  have ci : a = c := by
    have := coord i
    rw [Function.update_self, Units.val_mk0] at this
    exact mul_right_cancel₀ hi this
  exact h1 (ci.trans ck)

/-- 3. What normalises `T` permutes the `n` coordinate lines, so it is monomial. -/
lemma normalizer_le {a : F} (h0 : a ≠ 0) (h1 : a ≠ 1) {g : GL (Fin n) F}
    (hg : ∀ s ∈ T n F, g⁻¹ * s * g ∈ T n F) : g ∈ N n F := by
  -- column `j` is `g e_j`
  have col (j : Fin n) : ∃ i, ∀ k, g.1 k j ≠ 0 ↔ k = i := by
    refine fixed_line (v := fun k => g.1 k j) h0 h1 (fun h => ?_) fun t => ?_
    · have e : (g⁻¹ * g).1 j j = ∑ k, g⁻¹.1 j k * g.1 k j := Matrix.mul_apply
      rw [inv_mul_cancel] at e
      simp [fun k => congrFun h k] at e
    · obtain ⟨t', ht'⟩ := hg _ ⟨t, rfl⟩
      have e : D t * g = g * D t' := by rw [ht']; group
      refine ⟨t' j, funext fun k => ?_⟩
      have := congrArg (fun x : GL (Fin n) F => x.1 k j) e
      change (diagonal (fun i => (t i : F)) * g.1 : Matrix (Fin n) (Fin n) F) k j =
        (g.1 * diagonal (fun i => (t' i : F)) : Matrix (Fin n) (Fin n) F) k j at this
      rw [diagonal_mul, mul_diagonal] at this
      change (diagonal _ *ᵥ _) k = _
      rw [mulVec_diagonal, this]; simp [mul_comm]
  choose w hw using col
  -- no row is zero, so the non-zero entries lie in `n` different rows
  have sur : Function.Surjective w := fun i => by
    by_contra! h
    have e : (g * g⁻¹).1 i i = ∑ k, g.1 i k * g⁻¹.1 k i := Matrix.mul_apply
    have z (k) : g.1 i k = 0 := by
      by_contra hne; exact h k ((hw k i).1 hne).symm
    rw [mul_inv_cancel] at e
    simp [z] at e
  have bij := Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 sur)
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨j, rfl⟩ := sur i
    exact ⟨j, (hw j _).2 rfl, fun k hk => bij.1 ((hw k _).1 hk).symm⟩
  · exact ⟨w j, (hw j _).2 rfl, fun k hk => (hw j k).1 hk⟩

/-- grp.linear.monomial-group.proof-permute-the-eigenlines-of-the-diagonal-group -/
theorem monomialGroup (n : ℕ) (F : Type*) [Field F] :
    -- the subgroups: `N` monomial, `T` diagonal, `W` permutation matrices
    ((∀ g : GL (Fin n) F, g ∈ N n F ↔
        (∀ i, ∃! j, g.1 i j ≠ 0) ∧ ∀ j, ∃! i, g.1 i j ≠ 0) ∧
      (∀ g : GL (Fin n) F, g ∈ T n F ↔ ∀ i j, i ≠ j → g.1 i j = 0) ∧
      (∀ g : GL (Fin n) F, g ∈ W n F ↔
        ∃ w : Equiv.Perm (Fin n), ∀ i j, g.1 i j = if i = w j then 1 else 0)) ∧
    -- 1
    ((T n F ≤ N n F ∧ W n F ≤ N n F ∧ ((T n F).subgroupOf (N n F)).Normal ∧ T n F ⊓ W n F = ⊥ ∧
        ∀ g ∈ N n F, ∃ t ∈ T n F, ∃ w ∈ W n F, g = t * w) ∧
      (∀ g ∈ N n F, ∃! p : GL (Fin n) F × Equiv.Perm (Fin n), p.1 ∈ T n F ∧ g = p.1 * P p.2) ∧
      (∀ w (t : Fin n → Fˣ), P w * D t * (P w)⁻¹ = D (F := F) fun i => t (w⁻¹ i)) ∧
      (∃ e : (Fin n → Fˣ) ⋊[permute n F] Equiv.Perm (Fin n) ≃* N n F,
        ∀ x, (e x).1 = D x.left * P x.right) ∧
      (Finite F → Nat.card (N n F) = (Nat.card F - 1) ^ n * n.factorial)) ∧
    -- 2
    (∀ g : GL (Fin n) F, (g ∈ N n F ∧ ∀ i j, j < i → g.1 i j = 0) ↔ g ∈ T n F) ∧
    -- 3
    ((∃ x y z : F, x ≠ y ∧ x ≠ z ∧ y ≠ z) →
      N n F = Subgroup.normalizer (T n F : Set (GL (Fin n) F))) := by
  refine ⟨⟨fun _ => Iff.rfl, mem_T, fun g => ⟨?_, ?_⟩⟩, ⟨⟨T_le_N, W_le_N, ⟨?_⟩, T_inf_W, ?_⟩, ?_, conj,
    ⟨MulEquiv.ofBijective _ mulMap_bijective, fun _ => rfl⟩, fun _ => card_N⟩, upper, ?_⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, fun _ _ => rfl⟩
  · rintro ⟨w, h⟩; exact ⟨w, Units.ext (by ext i j; exact (h i j).symm)⟩
  · intro s hs g; exact conj_mem g.2 hs
  · intro g hg
    obtain ⟨t, w, rfl⟩ := (mem_N g).1 hg
    exact ⟨_, ⟨t, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  · intro g hg
    obtain ⟨t, w, rfl⟩ := (mem_N g).1 hg
    refine ⟨(D t, w), ⟨⟨t, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨_, v⟩ ⟨⟨s, rfl⟩, h⟩
    obtain ⟨rfl, rfl⟩ := pair_unique h
    rfl
  · rintro ⟨x, y, z, hxy, hxz, hyz⟩
    obtain ⟨a, h0, h1⟩ : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
      by_contra! h
      have h' (u : F) : u = 0 ∨ u = 1 := or_iff_not_imp_left.2 (h u)
      rcases h' x with rfl | rfl <;> rcases h' y with rfl | rfl <;> rcases h' z with rfl | rfl <;>
        simp_all
    ext g
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro hg s
      refine ⟨conj_mem hg, fun h => ?_⟩
      have := conj_mem (inv_mem hg) h
      rwa [show g⁻¹ * (g * s * g⁻¹) * g⁻¹⁻¹ = s by group] at this
    · intro hg
      refine normalizer_le h0 h1 fun s hs => (hg _).2 ?_
      rwa [show g * (g⁻¹ * s * g) * g⁻¹ = s by group]

end Arche.Lessons.CertFour.LinEuclidean.Monomial
