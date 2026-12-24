import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Counting unipotent matrices (`grp.finite-linear.unipotent`)
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Unipotent
open Module Matrix
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable (F : Type*) [Field F]

/-- `g_m`, the number of the invertible matrices with `m` rows, as the number of the invertible
linear maps of `F ^ m`. -/
def gl (m : ℕ) : ℕ := Nat.card ((Fin m → F) ≃ₗ[F] (Fin m → F))

/-- `N_m`, the number of the nilpotent matrices with `m` rows, as the number of the nilpotent
linear maps of `F ^ m`. -/
def nil (m : ℕ) : ℕ := Nat.card {f : End F (Fin m → F) // IsNilpotent f}

lemma gl_matrix (m : ℕ) : gl F m = Nat.card (GL (Fin m) F) :=
  Nat.card_congr ((GeneralLinearGroup.toLin (n := Fin m) (R := F)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F _)).symm.toEquiv

lemma nil_matrix (m : ℕ) : nil F m = Nat.card {x : Matrix (Fin m) (Fin m) F // IsNilpotent x} :=
  Nat.card_congr ((toLinAlgEquiv' (R := F) (n := Fin m)).toEquiv.subtypeEquiv fun _ =>
    (IsNilpotent.map_iff (toLinAlgEquiv' (R := F) (n := Fin m)).injective).symm).symm

variable {F}
section Spaces
variable {W W' : Type*} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']
  [FiniteDimensional F W] [FiniteDimensional F W']

lemma card_equiv {m : ℕ} (h : finrank F W = m) (h' : finrank F W' = m) :
    Nat.card (W ≃ₗ[F] W') = gl F m := by
  let e : W ≃ₗ[F] (Fin m → F) := LinearEquiv.ofFinrankEq _ _ (by rw [h, finrank_fin_fun])
  let e' : W' ≃ₗ[F] (Fin m → F) := LinearEquiv.ofFinrankEq _ _ (by rw [h', finrank_fin_fun])
  exact Nat.card_congr
    { toFun := fun a => (e.symm.trans a).trans e'
      invFun := fun a => (e.trans a).trans e'.symm
      left_inv := fun a => by ext; simp
      right_inv := fun a => by ext; simp }

lemma card_nil {m : ℕ} (h : finrank F W = m) :
    Nat.card {f : End F W // IsNilpotent f} = nil F m := by
  let e : W ≃ₗ[F] (Fin m → F) := LinearEquiv.ofFinrankEq _ _ (by rw [h, finrank_fin_fun])
  exact Nat.card_congr (e.conjAlgEquiv F |>.toEquiv.subtypeEquiv fun _ =>
    (IsNilpotent.map_iff (e.conjAlgEquiv F).injective).symm)
end Spaces

/-- Counting by fibres. -/
lemma fibres {A P : Type*} [Finite A] [Finite P] (f : A → P) :
    Nat.card A = ∑ p : P, Nat.card {a // f a = p} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm

variable (F) in
/-- The pairs `(W, W')` of subspaces with `V = W ⊕ W'`. -/
abbrev Pairs (V : Type*) [AddCommGroup V] [Module F V] : Type _ :=
  {p : Submodule F V × Submodule F V // IsCompl p.1 p.2}

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The linear map that is `a` on `W` and `b` on `W'`. -/
abbrev glue {W W' X X' : Submodule F V} (h : IsCompl W W') (a : W →ₗ[F] X) (b : W' →ₗ[F] X') :
    End F V := LinearMap.ofIsCompl h (X.subtype ∘ₗ a) (X'.subtype ∘ₗ b)

lemma glue_left {W W' X X' : Submodule F V} (h : IsCompl W W') (a : W →ₗ[F] X) (b : W' →ₗ[F] X')
    (w : W) : glue h a b w = a w := by simp [glue]

lemma glue_right {W W' X X' : Submodule F V} (h : IsCompl W W') (a : W →ₗ[F] X) (b : W' →ₗ[F] X')
    (w : W') : glue h a b w = b w := by simp [glue]

lemma split {W W' : Submodule F V} (h : IsCompl W W') (v : V) :
    ∃ (w : W) (w' : W'), v = w + w' := by
  obtain ⟨w, hw, w', hw', e⟩ := Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
  exact ⟨⟨w, hw⟩, ⟨w', hw'⟩, e.symm⟩

/-- Two linear maps that agree on `W` and `W'` are equal. -/
lemma ext_split {W W' : Submodule F V} (h : IsCompl W W') {S T : End F V}
    (h1 : ∀ w : W, S w = T w) (h2 : ∀ w : W', S w = T w) : S = T := by
  ext v
  obtain ⟨w, w', rfl⟩ := split h v
  rw [map_add, map_add, h1, h2]

/-! ### Step 1: pairs of subspaces -/

/-- The image of a pair under an invertible linear map. -/
def move (p : Pairs F V) (P : V ≃ₗ[F] V) : Pairs F V :=
  ⟨(p.1.1.map P.toLinearMap, p.1.2.map P.toLinearMap),
    (Submodule.orderIsoMapComap P).isCompl_iff.mp p.2⟩

/-- An invertible map that carries `(W₀, W₀')` to `(W, W')` is given by the images of `W₀` and
`W₀'`. -/
lemma card_move [FiniteDimensional F V] (p r : Pairs F V) {k l : ℕ} (hk : finrank F p.1.1 = k)
    (hl : finrank F p.1.2 = l) (hk' : finrank F r.1.1 = k) (hl' : finrank F r.1.2 = l) :
    Nat.card {P : V ≃ₗ[F] V // move p P = r} = gl F k * gl F l := by
  rw [← card_equiv hk hk', ← card_equiv hl hl', ← Nat.card_prod]
  symm
  let E (x : (p.1.1 ≃ₗ[F] r.1.1) × (p.1.2 ≃ₗ[F] r.1.2)) : V ≃ₗ[F] V :=
    (Submodule.prodEquivOfIsCompl _ _ p.2).symm.trans
      ((x.1.prodCongr x.2).trans (Submodule.prodEquivOfIsCompl _ _ r.2))
  have E1 (x) (w : p.1.1) : E x w = x.1 w := by simp [E]
  have E2 (x) (w : p.1.2) : E x w = x.2 w := by simp [E]
  refine Nat.card_eq_of_bijective (fun x => ⟨E x, ?_⟩) ⟨fun x y h => ?_, fun ⟨P, hP⟩ => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (E1 x ⟨w, hw⟩) ▸ (x.1 ⟨w, hw⟩).2
      · intro hv
        refine ⟨x.1.symm ⟨v, hv⟩, Subtype.property _, ?_⟩
        exact (E1 x _).trans (by simp)
    · ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (E2 x ⟨w, hw⟩) ▸ (x.2 ⟨w, hw⟩).2
      · intro hv
        refine ⟨x.2.symm ⟨v, hv⟩, Subtype.property _, ?_⟩
        exact (E2 x _).trans (by simp)
  · have h : E x = E y := congrArg Subtype.val h
    refine Prod.ext (LinearEquiv.ext fun w => Subtype.ext ?_)
      (LinearEquiv.ext fun w => Subtype.ext ?_)
    · rw [← E1, ← E1, h]
    · rw [← E2, ← E2, h]
  · have h1 : p.1.1.map P.toLinearMap = r.1.1 := congrArg (fun s : Pairs F V => s.1.1) hP
    have h2 : p.1.2.map P.toLinearMap = r.1.2 := congrArg (fun s : Pairs F V => s.1.2) hP
    refine ⟨(P.ofSubmodules _ _ h1, P.ofSubmodules _ _ h2), Subtype.ext ?_⟩
    apply LinearEquiv.toLinearMap_injective
    exact ext_split p.2 (fun w => (E1 _ w).trans rfl) (fun w => (E2 _ w).trans rfl)

lemma fin_V (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite F]
    [FiniteDimensional F V] : Finite V := Module.finite_of_finite F

variable [Finite F] [FiniteDimensional F V]

instance : Finite (End F V) := by
  have : Finite V := fin_V F
  exact Finite.of_injective _ DFunLike.coe_injective

instance : Finite (V ≃ₗ[F] V) := by
  have : Finite V := fin_V F
  exact Finite.of_injective _ DFunLike.coe_injective

instance : Finite (Pairs F V) := by
  have : Finite V := fin_V F
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  exact Subtype.finite

/-- Step 1: the number of the pairs with `dim W = k` is `g_n / (g_k g_{n - k})`. -/
lemma pairs {n k : ℕ} (hn : finrank F V = n) (hk : k ≤ n) :
    Nat.card {p : Pairs F V // finrank F p.1.1 = k} * (gl F k * gl F (n - k)) = gl F n := by
  have dim (p : Pairs F V) (h : finrank F p.1.1 = k) : finrank F p.1.2 = n - k := by
    have := Submodule.finrank_add_eq_of_isCompl p.2
    omega
  -- there is a pair
  obtain ⟨p₀, h₀⟩ : ∃ p : Pairs F V, finrank F p.1.1 = k := by
    obtain ⟨s, hs, li⟩ := exists_finset_linearIndependent_of_le_finrank (R := F) (M := V)
      (hn.symm ▸ hk)
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (Submodule.span F (s : Set V))
    exact ⟨⟨(Submodule.span F (s : Set V), W'), hW'⟩, (finrank_span_finset_eq_card li).trans hs⟩
  have mv (P : V ≃ₗ[F] V) : finrank F (move p₀ P).1.1 = k := by
    rw [← h₀]; exact LinearEquiv.finrank_map_eq P p₀.1.1
  rw [← card_equiv hn hn, fibres (fun P : V ≃ₗ[F] V =>
    (⟨move p₀ P, mv P⟩ : {p : Pairs F V // finrank F p.1.1 = k}))]
  rw [Finset.sum_congr rfl (g := fun _ => gl F k * gl F (n - k)) fun r _ => by
    rw [← card_move p₀ r.1 h₀ (dim _ h₀) r.2 (dim _ r.2)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun P => Subtype.ext_iff)]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

/-! ### Step 2: an equation -/

omit [Finite F] in
/-- The decomposition `V = ker T ^ n ⊕ im T ^ n`, for `n = dim V`. -/
lemma fitting {n : ℕ} (hn : finrank F V = n) (T : End F V) :
    IsCompl (LinearMap.ker (T ^ n)) (LinearMap.range (T ^ n)) := by
  rw [Submodule.isCompl_iff_disjoint _ _ (by
    rw [add_comm, LinearMap.finrank_range_add_finrank_ker]), Submodule.disjoint_def]
  rintro _ hx ⟨y, rfl⟩
  have h : y ∈ LinearMap.ker (T ^ (n + n)) := by
    rw [pow_add]; exact hx
  rw [End.ker_pow_eq_ker_pow_finrank_of_le (by omega), hn] at h
  exact h

omit [Finite F] [FiniteDimensional F V] in
lemma glue_pow {W W' : Submodule F V} (h : IsCompl W W') (a : End F W) (b : End F W') (m : ℕ) :
    glue h a b ^ m = glue h (a ^ m) (b ^ m) := by
  induction m with
  | zero =>
    refine ext_split h (fun w => ?_) fun w => ?_
    · rw [glue_left]; simp
    · rw [glue_right]; simp
  | succ m ih =>
    rw [pow_succ, ih]
    refine ext_split h (fun w => ?_) fun w => ?_
    · rw [glue_left, mul_apply_eq_comp, glue_left, glue_left, pow_succ]; rfl
    · rw [glue_right, mul_apply_eq_comp, glue_right, glue_right, pow_succ]; rfl

omit [Finite F] in
/-- The linear maps with the pair `(W, W')` are given by a nilpotent map of `W` and an invertible
one of `W'`. -/
lemma card_fitting {n : ℕ} (hn : finrank F V = n) (r : Pairs F V) {k l : ℕ}
    (hk : finrank F r.1.1 = k) (hl : finrank F r.1.2 = l) :
    Nat.card {T : End F V // (⟨(LinearMap.ker (T ^ n), LinearMap.range (T ^ n)), fitting hn T⟩ :
      Pairs F V) = r} = nil F k * gl F l := by
  rw [← card_nil hk, ← card_equiv hl hl, ← Nat.card_prod]
  symm
  have le : finrank F r.1.1 ≤ n := hn ▸ Submodule.finrank_le _
  refine Nat.card_eq_of_bijective (fun x => ⟨glue r.2 x.1.1 x.2.toLinearMap, ?_⟩)
    ⟨fun x y h => ?_, fun ⟨T, hT⟩ => ?_⟩
  · -- for the glued map the pair is `(W, W')`
    have z : x.1.1 ^ n = 0 := pow_eq_zero_of_le le (by
      obtain ⟨m, hm⟩ := x.1.2
      have := End.ker_pow_eq_ker_pow_finrank_of_le (f := x.1.1) (le_max_right m _)
      rw [pow_eq_zero_of_le (le_max_left m _) hm, LinearMap.ker_zero, eq_comm,
        LinearMap.ker_eq_top] at this
      exact this)
    have b1 : Function.Bijective (x.2.toLinearMap ^ n : End F r.1.2) := by
      rw [FunLike.coe_pow_eq_iterate]; exact x.2.bijective.iterate n
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext v
      obtain ⟨w, w', rfl⟩ := split r.2 v
      change (glue r.2 x.1.1 x.2.toLinearMap ^ n) (w + w') = 0 ↔ _
      rw [glue_pow, map_add, glue_left, glue_right, z, LinearMap.zero_apply, Submodule.coe_zero,
        zero_add, Submodule.coe_eq_zero, map_eq_zero_iff _ b1.1]
      constructor
      · rintro rfl; simp
      · intro h
        have h' : (w' : V) ∈ r.1.1 := by simpa using sub_mem h w.2
        exact Subtype.ext (Submodule.disjoint_def.mp r.2.disjoint _ h' w'.2)
    · ext v
      change (∃ u, (glue r.2 x.1.1 x.2.toLinearMap ^ n) u = v) ↔ _
      rw [glue_pow]
      constructor
      · rintro ⟨u, rfl⟩
        obtain ⟨w, w', rfl⟩ := split r.2 u
        rw [map_add, glue_left, glue_right, z, LinearMap.zero_apply, Submodule.coe_zero, zero_add]
        exact Subtype.property _
      · intro hv
        obtain ⟨u, hu⟩ := b1.2 ⟨v, hv⟩
        exact ⟨u, by rw [glue_right, hu]⟩
  · have h : glue r.2 x.1.1 x.2.toLinearMap = glue r.2 y.1.1 y.2.toLinearMap :=
      congrArg Subtype.val h
    refine Prod.ext (Subtype.ext (LinearMap.ext fun w => Subtype.ext ?_))
      (LinearEquiv.ext fun w => Subtype.ext ?_)
    · have := congrArg (fun S : End F V => S w) h
      simpa only [glue_left] using this
    · have := congrArg (fun S : End F V => S w) h
      simpa only [glue_right, LinearEquiv.coe_toLinearMap] using this
  · -- conversely `T` respects `ker T ^ n` and `im T ^ n`
    subst hT
    dsimp only
    have c (v : V) : (T ^ n) (T v) = T ((T ^ n) v) := by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, pow_succ']
    let a : End F (LinearMap.ker (T ^ n)) := T.restrict fun v hv => by
      rw [LinearMap.mem_ker] at hv ⊢; rw [c, hv, map_zero]
    let b : End F (LinearMap.range (T ^ n)) := T.restrict fun v hv => by
      obtain ⟨u, rfl⟩ := hv; exact ⟨T u, c u⟩
    have ha : IsNilpotent a := ⟨n, by
      ext v
      rw [Module.End.pow_restrict]
      exact v.2⟩
    have hb : Function.Injective b := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hv : T v = 0 := congrArg Subtype.val hv
      refine Subtype.ext (Submodule.disjoint_def.mp (fitting hn T).disjoint _ ?_ v.2)
      rcases n with _ | n
      · have : Subsingleton V := finrank_zero_iff.mp hn
        exact Subsingleton.elim _ _
      · have e (x : V) : (T ^ (n + 1)) x = (T ^ n) (T x) := by rw [pow_succ]; rfl
        rw [LinearMap.mem_ker, e, hv, map_zero]
    refine ⟨(⟨a, ha⟩, LinearEquiv.ofInjectiveEndo b hb), Subtype.ext ?_⟩
    exact ext_split (fitting hn T) (fun w => glue_left _ _ _ w) (fun w => glue_right _ _ _ w)

omit [Finite F] in
lemma gl_pos [Finite F] (m : ℕ) : 0 < gl F m := by
  have : Finite ((Fin m → F) ≃ₗ[F] (Fin m → F)) := inferInstance
  exact Nat.card_pos

variable (F) in
/-- Step 2. -/
lemma equation (n : ℕ) : (Nat.card F : ℚ) ^ (n ^ 2) / gl F n =
    ∑ k ∈ Finset.range (n + 1), (nil F k : ℚ) / gl F k := by
  have hn : finrank F (Fin n → F) = n := finrank_fin_fun F
  have h := fibres fun T : End F (Fin n → F) =>
    (⟨(LinearMap.ker (T ^ n), LinearMap.range (T ^ n)), fitting hn T⟩ : Pairs F (Fin n → F))
  have cE : Nat.card (End F (Fin n → F)) = Nat.card F ^ (n ^ 2) := by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_linearMap, hn, sq]
  have le (r : Pairs F (Fin n → F)) : finrank F r.1.1 + finrank F r.1.2 = n := by
    rw [Submodule.finrank_add_eq_of_isCompl r.2, hn]
  rw [cE, Finset.sum_congr rfl fun r _ => card_fitting hn r rfl
    (show finrank F r.1.2 = n - finrank F r.1.1 by have := le r; omega),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
      (g := fun r : Pairs F (Fin n → F) => finrank F r.1.1)
      (fun r _ => Finset.mem_range.mpr (by have := le r; omega))] at h
  have pos (m : ℕ) : (gl F m : ℚ) ≠ 0 := by exact_mod_cast (gl_pos m).ne'
  rw [div_eq_iff (pos n), Finset.sum_mul]
  rw [show (Nat.card F : ℚ) ^ (n ^ 2) = ((Nat.card F ^ (n ^ 2) : ℕ) : ℚ) by push_cast; rfl, h]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [Finset.sum_congr rfl (g := fun _ => (nil F k : ℚ) * gl F (n - k)) fun r hr => by
    rw [(Finset.mem_filter.mp hr).2], Finset.sum_const, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← pairs hn hk]
  push_cast
  have := pos k
  field_simp

/-! ### Step 3: the solution -/

variable (F) in
/-- From the order of the group of invertible matrices. -/
lemma gl_succ (n : ℕ) : (gl F (n + 1) : ℚ) =
    ((Nat.card F : ℚ) ^ (n + 1) - 1) * (Nat.card F : ℚ) ^ n * gl F n := by
  have q : 1 ≤ Nat.card F := Nat.card_pos
  have val (m : ℕ) : (gl F m : ℚ) = ∏ i ∈ Finset.range m, ((Nat.card F : ℚ) ^ m - (Nat.card F : ℚ) ^ i) := by
    rw [gl_matrix, card_GL_field, ← Finset.prod_range fun i => Fintype.card F ^ m - Fintype.card F ^ i,
      Nat.cast_prod, ← Nat.card_eq_fintype_card]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right q (Finset.mem_range.mp hi).le)]
    push_cast; rfl
  rw [val, val, Finset.prod_range_succ', pow_zero, mul_comm, mul_assoc]
  congr 1
  rw [Finset.prod_congr rfl fun i _ => show (Nat.card F : ℚ) ^ (n + 1) - (Nat.card F : ℚ) ^ (i + 1) =
    Nat.card F * ((Nat.card F : ℚ) ^ n - (Nat.card F : ℚ) ^ i) by ring, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]

variable (F) in
/-- Step 3. -/
lemma count_nil {n : ℕ} (hn : 1 ≤ n) : nil F n = Nat.card F ^ (n ^ 2 - n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have q : 1 < Nat.card F := Finite.one_lt_card
  have h1 := equation F (m + 1)
  rw [Finset.sum_range_succ, ← equation F m] at h1
  have p1 : (gl F m : ℚ) ≠ 0 := by exact_mod_cast (gl_pos m).ne'
  have p2 : (gl F (m + 1) : ℚ) ≠ 0 := by exact_mod_cast (gl_pos (m + 1)).ne'
  have e := gl_succ F m
  have r : (Nat.card F : ℚ) ≠ 0 := by exact_mod_cast (by omega : Nat.card F ≠ 0)
  -- `a_{n-1} = a_n (1 - q⁻ⁿ)`
  have a : (Nat.card F : ℚ) ^ (m ^ 2) / gl F m = (Nat.card F : ℚ) ^ ((m + 1) ^ 2) / gl F (m + 1) *
      (1 - ((Nat.card F : ℚ) ^ (m + 1))⁻¹) := by
    have s : (Nat.card F : ℚ) ^ (m + 1) - 1 ≠ 0 := by
      have : (1 : ℚ) < (Nat.card F : ℚ) ^ (m + 1) := one_lt_pow₀ (by exact_mod_cast q) (by omega)
      linarith
    rw [e]
    field_simp
    ring
  rw [a] at h1
  have key : (nil F (m + 1) : ℚ) = (Nat.card F : ℚ) ^ ((m + 1) ^ 2) * ((Nat.card F : ℚ) ^ (m + 1))⁻¹ := by
    field_simp at h1 ⊢
    linear_combination -h1
  have : (nil F (m + 1) : ℚ) = ((Nat.card F ^ ((m + 1) ^ 2 - (m + 1)) : ℕ) : ℚ) := by
    rw [key, Nat.cast_pow, pow_sub₀ _ r (by nlinarith)]
  exact_mod_cast this

/-! ### Step 4: unipotent matrices -/

/-- `1 + y` has the inverse `1 - y + y² - ⋯`. -/
lemma inverse {R : Type*} [Ring R] {y : R} {m : ℕ} (h : y ^ m = 0) :
    (1 + y) * ∑ i ∈ Finset.range m, (-1) ^ i * y ^ i = 1 ∧
      (∑ i ∈ Finset.range m, (-1) ^ i * y ^ i) * (1 + y) = 1 := by
  have e : ∑ i ∈ Finset.range m, (-1) ^ i * y ^ i = ∑ i ∈ Finset.range m, (-y) ^ i :=
    Finset.sum_congr rfl fun i _ => (neg_pow y i).symm
  have z : (-y) ^ m = 0 := by rw [neg_pow, h, mul_zero]
  have h1 := mul_neg_geom_sum (-y) m
  have h2 := geom_sum_mul_neg (-y) m
  rw [sub_neg_eq_add, z, sub_zero] at h1 h2
  rw [e]
  exact ⟨h1, h2⟩

/-- The number of the positions above the diagonal. -/
lemma positions (n : ℕ) : Nat.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have h : Nat.card {p : Fin n × Fin n // p.1 < p.2} = ∑ j ∈ Finset.range n, j := by
    have key (j : Fin n) : Nat.card {a : {p : Fin n × Fin n // p.1 < p.2} // a.1.2 = j} = j.1 := by
      conv_rhs => rw [← Nat.card_fin j.1]
      exact Nat.card_congr
        { toFun := fun p => ⟨p.1.1.1, by have := p.1.2; rw [p.2] at this; exact this⟩
          invFun := fun i => ⟨⟨(⟨i, i.2.trans j.2⟩, j), i.2⟩, rfl⟩
          left_inv := fun ⟨⟨⟨a, c⟩, h⟩, e⟩ => by subst e; rfl
          right_inv := fun _ => rfl }
    rw [fibres (fun p : {p : Fin n × Fin n // p.1 < p.2} => p.1.2), Finset.sum_range]
    exact Finset.sum_congr (by ext; simp) fun j _ => key j
  rw [h, Finset.sum_range_id]

/-- An upper triangular matrix with `1` on the diagonal has `n (n - 1) / 2` free entries. -/
lemma count_upper (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Nat.card {x : Matrix (Fin n) (Fin n) F // (∀ i, x i i = 1) ∧ ∀ i j, j < i → x i j = 0} =
      Nat.card F ^ (n * (n - 1) / 2) := by
  rw [← positions, ← Nat.card_fun]
  refine Nat.card_congr
    { toFun := fun x p => x.1 p.1.1 p.1.2
      invFun := fun f => ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
        if i = j then 1 else 0, fun i => by simp, fun i j h => by simp [h.not_gt, h.ne']⟩
      left_inv := fun x => Subtype.ext (Matrix.ext fun i j => ?_)
      right_inv := fun f => funext fun p => by simp [p.2] }
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp [x.2.1]
  · simp [h.not_gt, h.ne', x.2.2 i j h]

/-- `grp.finite-linear.unipotent.proof`. Let `F` be a field with `q` elements and `n ≥ 1`. There are
`q ^ (n ^ 2 - n)` nilpotent matrices with `n` rows and columns and as many unipotent ones; the
unipotent ones are invertible; and their number is the square of the number `q ^ (n (n - 1) / 2)` of
the upper triangular matrices with `1` on the diagonal. -/
theorem unipotent (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 1 ≤ n) :
    {x : Matrix (Fin n) (Fin n) F | IsNilpotent x}.ncard = Nat.card F ^ (n ^ 2 - n) ∧
    {x : Matrix (Fin n) (Fin n) F | IsNilpotent (x - 1)}.ncard = Nat.card F ^ (n ^ 2 - n) ∧
    (∀ x : Matrix (Fin n) (Fin n) F, IsNilpotent (x - 1) → IsUnit x) ∧
    {x : Matrix (Fin n) (Fin n) F | (∀ i, x i i = 1) ∧ ∀ i j, j < i → x i j = 0}.ncard =
      Nat.card F ^ (n * (n - 1) / 2) ∧
    {x : Matrix (Fin n) (Fin n) F | IsNilpotent (x - 1)}.ncard =
      {x : Matrix (Fin n) (Fin n) F |
        (∀ i, x i i = 1) ∧ ∀ i j, j < i → x i j = 0}.ncard ^ 2 := by
  have a : {x : Matrix (Fin n) (Fin n) F | IsNilpotent x}.ncard = Nat.card F ^ (n ^ 2 - n) := by
    rw [← count_nil F hn, nil_matrix]; rfl
  have b : {x : Matrix (Fin n) (Fin n) F | IsNilpotent (x - 1)}.ncard =
      Nat.card F ^ (n ^ 2 - n) := by
    rw [← a]
    exact Nat.card_congr ((Equiv.subRight 1).subtypeEquiv fun _ => Iff.rfl)
  have c : {x : Matrix (Fin n) (Fin n) F | (∀ i, x i i = 1) ∧ ∀ i j, j < i → x i j = 0}.ncard =
      Nat.card F ^ (n * (n - 1) / 2) := count_upper F n
  refine ⟨a, b, fun x ⟨m, hm⟩ => ?_, c, ?_⟩
  · obtain ⟨h1, h2⟩ := inverse hm
    rw [add_sub_cancel] at h1 h2
    exact ⟨⟨x, _, h1, h2⟩, rfl⟩
  · rw [b, c, ← pow_mul, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd, sq, Nat.mul_sub_one]

end Arche.Lessons.FiniteLinear.Unipotent
