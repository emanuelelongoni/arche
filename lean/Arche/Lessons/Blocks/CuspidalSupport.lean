import Arche.Lessons.Blocks.ParabolicInduction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Every irreducible representation of `GL_n(F)` comes from a cuspidal one

A sum `n = n_1 + ⋯ + n_k` with `n_i ≥ 1` is given by the monotone map `b` from `{1, …, n}` onto
`{1, …, k}` that sends an index to its block. The indices are taken in any finite linear order `ι`,
so that the blocks `{j // b j = i}`, of order `n_i`, are index sets of the same kind.
-/

namespace Arche.Lessons.Blocks.CuspidalSupport

open Representation ParabolicInduction Finset Matrix

section Groups

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {k : ℕ} (b : ι → Fin k)

/-- The parabolic subgroup: the invertible block matrices with zeros below the diagonal blocks. -/
def parabolic (F : Type*) [Field F] (b : ι → Fin k) : Subgroup (GL ι F) where
  carrier := {g | (g : Matrix ι ι F).BlockTriangular b}
  one_mem' := blockTriangular_one
  mul_mem' := fun h h' => BlockTriangular.mul h h'
  inv_mem' := fun {g} h => by
    change ((g⁻¹ : GL ι F) : Matrix ι ι F).BlockTriangular b
    rw [Matrix.coe_units_inv]
    have : Invertible (g : Matrix ι ι F) := g.invertible
    exact blockTriangular_inv_of_blockTriangular h

theorem mem_parabolic {b : ι → Fin k} {g : GL ι F} :
    g ∈ parabolic F b ↔ ∀ i j, b j < b i → (g : Matrix ι ι F) i j = 0 := Iff.rfl

/-- The Levi subgroup is the product of the groups `GL` of the blocks. -/
abbrev Levi (F : Type*) [Field F] (b : ι → Fin k) := ∀ i : Fin k, GL {j // b j = i} F

omit [DecidableEq ι] in
theorem sum_block {b : ι → Fin k} {i : Fin k} (f : ι → F) (h : ∀ m, b m ≠ i → f m = 0) :
    ∑ m, f m = ∑ m : {j // b j = i}, f m := by
  rw [← Finset.sum_subtype (univ.filter fun j => b j = i) (by simp) f]
  exact (Finset.sum_filter_of_ne fun m _ hm => by_contra fun h' => hm (h m h')).symm

/-- The map `P → L`, which sends a block matrix to its diagonal blocks. -/
def toLevi : parabolic F b →* Levi F b :=
  MonoidHom.pi fun i => MonoidHom.toHomUnits
    { toFun := fun g => ((g : GL ι F) : Matrix ι ι F).submatrix Subtype.val Subtype.val
      map_one' := by simp
      map_mul' := fun g h => by
        ext ⟨j, hj⟩ ⟨m, hm⟩
        rw [submatrix_apply, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
        refine sum_block (i := i) _ fun l hl => ?_
        rcases lt_or_gt_of_ne hl with h1 | h1
        · rw [mem_parabolic.1 g.2 j l (by rw [hj]; exact h1), zero_mul]
        · rw [mem_parabolic.1 h.2 l m (by rw [hm]; exact h1), mul_zero] }

theorem toLevi_apply (g : parabolic F b) (i : Fin k) (j m : {j // b j = i}) :
    (toLevi b g i : Matrix _ _ F) j m = ((g : GL ι F) : Matrix ι ι F) j m := rfl

/-- The block diagonal matrix with given blocks. -/
def diagMatrix (l : ∀ i : Fin k, Matrix {j // b j = i} {j // b j = i} F) : Matrix ι ι F :=
  fun j m => if h : b m = b j then l (b j) ⟨j, rfl⟩ ⟨m, h⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
theorem diagMatrix_block (l : ∀ i : Fin k, Matrix {j // b j = i} {j // b j = i} F) {i : Fin k}
    {j m : ι} (hj : b j = i) (hm : b m = i) : diagMatrix b l j m = l i ⟨j, hj⟩ ⟨m, hm⟩ := by
  subst hj
  simp [diagMatrix, hm]

omit [Fintype ι] [DecidableEq ι] in
theorem diagMatrix_ne (l : ∀ i : Fin k, Matrix {j // b j = i} {j // b j = i} F)
    {j m : ι} (h : b m ≠ b j) : diagMatrix b l j m = 0 := by
  simp [diagMatrix, h]

/-- The block diagonal matrices, as a homomorphism. -/
def diagHom : Levi F b →* Matrix ι ι F where
  toFun l := diagMatrix b fun i => l i
  map_one' := by
    ext j m
    by_cases h : b m = b j
    · rw [diagMatrix_block b _ rfl h]
      simp [Matrix.one_apply]
    · rw [diagMatrix_ne b _ h, Matrix.one_apply_ne]
      rintro rfl
      exact h rfl
  map_mul' l l' := by
    ext j m
    change diagMatrix b _ j m = ∑ q, diagMatrix b _ j q * diagMatrix b _ q m
    by_cases h : b m = b j
    · rw [diagMatrix_block b _ rfl h, sum_block (b := b) (i := b j)]
      · simp only [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
        refine sum_congr rfl fun q _ => ?_
        rw [diagMatrix_block b _ rfl q.2, diagMatrix_block b _ q.2 h]
      · intro q hq
        rw [diagMatrix_ne b _ hq, zero_mul]
    · rw [diagMatrix_ne b _ h]
      symm
      refine sum_eq_zero fun q _ => ?_
      by_cases hq : b q = b j
      · rw [diagMatrix_ne b (j := q) (m := m) _ (by rw [hq]; exact h), mul_zero]
      · rw [diagMatrix_ne b _ hq, zero_mul]

/-- The map `L → P`. -/
def ofLevi : Levi F b →* parabolic F b :=
  (MonoidHom.toHomUnits (diagHom (F := F) b)).codRestrict (parabolic F b) fun l =>
    mem_parabolic.2 fun j m h => by
      change diagMatrix b (fun i => (l i : Matrix _ _ F)) j m = 0
      exact diagMatrix_ne b _ h.ne

theorem toLevi_ofLevi (l : Levi F b) : toLevi b (ofLevi b l) = l := by
  funext i
  refine Units.ext (Matrix.ext fun j m => ?_)
  rw [toLevi_apply]
  exact diagMatrix_block b (fun i => (l i : Matrix _ _ F)) j.2 m.2

/-- The group `U`: the matrices in `P` in which each diagonal block is `1`. -/
abbrev unipotent (F : Type*) [Field F] (b : ι → Fin k) : Subgroup (GL ι F) :=
  radical (toLevi (F := F) b)

theorem mem_unipotent {b : ι → Fin k} {g : GL ι F} :
    g ∈ unipotent F b ↔ (∀ i j, b j < b i → (g : Matrix ι ι F) i j = 0) ∧
      ∀ i j, b i = b j → (g : Matrix ι ι F) i j = (1 : Matrix ι ι F) i j := by
  rw [mem_radical]
  constructor
  · rintro ⟨h, h1⟩
    refine ⟨mem_parabolic.1 h, fun i j hij => ?_⟩
    have h2 := toLevi_apply b ⟨g, h⟩ (b j) ⟨i, hij⟩ ⟨j, rfl⟩
    rw [h1] at h2
    rw [← h2]
    simp [Matrix.one_apply]
  · rintro ⟨h, h1⟩
    refine ⟨mem_parabolic.2 h, funext fun i => Units.ext (Matrix.ext fun j m => ?_)⟩
    rw [toLevi_apply, h1 _ _ (j.2.trans m.2.symm)]
    simp [Matrix.one_apply, Subtype.ext_iff]

end Groups

section Cuspidal

universe u v

variable {F : Type u} [Field F] {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- An irreducible representation of `GL_ι(F)` is cuspidal if `V^U = 0` for all proper parabolic
subgroups, that is, for all sums with at least two parts. -/
def IsCuspidal (ρ : Representation ℂ (GL ι F) V) : Prop :=
  IsIrreducible ρ ∧ ∀ (k : ℕ) (b : ι → Fin k), Monotone b → Function.Surjective b → 2 ≤ k →
    fixed ρ (unipotent F b) = ⊥

/-- The representation `Ind_P^G W` of `GL_ι(F)`, for a representation `W` of the Levi subgroup. -/
noncomputable abbrev parabolicInd {k : ℕ} (b : ι → Fin k) {W : Type*} [AddCommMonoid W]
    [Module ℂ W] (σ : Representation ℂ (Levi F b) W) := Ind (toLevi b) σ

omit [DecidableEq ι] in
/-- A sum in which one part is replaced by a sum with at least two parts. -/
theorem refine_sum {k k' : ℕ} {b : ι → Fin k} (hb : Monotone b) (hs : Function.Surjective b)
    {i : Fin k} {b' : {j // b j = i} → Fin k'} (hb' : Monotone b') (hs' : Function.Surjective b')
    (hk' : 2 ≤ k') :
    ∃ (m : ℕ) (c : ι → Fin m), Monotone c ∧ Function.Surjective c ∧ k < m ∧
      (∀ j l, b j < b l → c j < c l) ∧ (∀ j l, b j = b l → b j ≠ i → c j = c l) ∧
      ∀ j l (hj : b j = i) (hl : b l = i), (c j < c l ↔ b' ⟨j, hj⟩ < b' ⟨l, hl⟩) ∧
        (c j = c l ↔ b' ⟨j, hj⟩ = b' ⟨l, hl⟩) := by
  classical
  let d (j : ι) : ℕ := if h : b j = i then b' ⟨j, h⟩ else 0
  have hd {j : ι} (h : b j = i) : d j = b' ⟨j, h⟩ := dite_eq_left h
  let c₀ (j : ι) : Fin k ×ₗ ℕ := toLex (b j, d j)
  have hlt (j l : ι) (h : b j < b l) : c₀ j < c₀ l := Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have hmono : Monotone c₀ := fun j l hjl => by
    rcases (hb hjl).lt_or_eq with h | h
    · exact (hlt j l h).le
    · refine Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h, ?_⟩)
      by_cases hi : b l = i
      · change d j ≤ d l
        rw [hd hi, hd (h.trans hi)]
        exact hb' (show (⟨j, h.trans hi⟩ : {j // b j = i}) ≤ ⟨l, hi⟩ from hjl)
      · have h1 : d j = 0 := dite_eq_right (by rw [h]; exact hi)
        change d j ≤ d l
        rw [h1]; exact Nat.zero_le _
  have hblock (j l : ι) (hj : b j = i) (hl : b l = i) :
      (c₀ j < c₀ l ↔ b' ⟨j, hj⟩ < b' ⟨l, hl⟩) ∧ (c₀ j = c₀ l ↔ b' ⟨j, hj⟩ = b' ⟨l, hl⟩) := by
    constructor
    · rw [Prod.Lex.toLex_lt_toLex]
      simp [hj, hl, hd hj, hd hl]
    · rw [toLex_inj, Prod.mk.injEq]
      simp only [hj, hl, hd hj, hd hl, true_and]
      exact Fin.val_inj
  let R := Set.range c₀
  have : Fintype R := Fintype.ofFinite _
  let e : R ≃o Fin (Fintype.card R) := (Fintype.orderIsoFinOfCardEq R rfl).symm
  let c (j : ι) : Fin (Fintype.card R) := e ⟨c₀ j, Set.mem_range_self j⟩
  have hc1 (j l : ι) : c j < c l ↔ c₀ j < c₀ l := e.lt_iff_lt
  have hc2 (j l : ι) : c j = c l ↔ c₀ j = c₀ l := 
    e.injective.eq_iff.trans Subtype.mk_eq_mk
  have hother (j l : ι) (h : b j = b l) (hj : b j ≠ i) : c₀ j = c₀ l := by
    have h1 : d j = 0 := dite_eq_right hj
    have h2 : d l = 0 := dite_eq_right (by rw [← h]; exact hj)
    simp only [c₀, h, h1, h2]
  refine ⟨_, c, fun j l h => e.monotone (hmono h), fun q => ?_, ?_,
    fun j l h => (hc1 j l).2 (hlt j l h), fun j l h hj => (hc2 j l).2 (hother j l h hj),
    fun j l hj hl => ⟨(hc1 j l).trans (hblock j l hj hl).1, (hc2 j l).trans (hblock j l hj hl).2⟩⟩
  · obtain ⟨⟨_, j, rfl⟩, h⟩ := e.surjective q
    exact ⟨j, h⟩
  · -- the map to the blocks of `b` is onto and not injective
    let f : R → Fin k := fun r => (ofLex r.1).1
    have hf : Function.Surjective f := fun a => by
      obtain ⟨j, rfl⟩ := hs a
      exact ⟨⟨c₀ j, Set.mem_range_self j⟩, rfl⟩
    have hf' : ¬ Function.Injective f := fun hinj => by
      obtain ⟨⟨j, hj⟩, ej⟩ := hs' ⟨0, by omega⟩
      obtain ⟨⟨l, hl⟩, el⟩ := hs' ⟨1, by omega⟩
      have h1 : f ⟨c₀ j, Set.mem_range_self j⟩ = f ⟨c₀ l, Set.mem_range_self l⟩ := hj.trans hl.symm
      have h2 := (hblock j l hj hl).2.1 (congrArg Subtype.val (hinj h1))
      rw [ej, el] at h2
      simp at h2
    simpa using Fintype.card_lt_of_surjective_not_injective f hf hf'

omit [LinearOrder ι] in
/-- The group `U'U` belongs to the sum in which `n_i` is replaced by the parts for `P'`. -/
theorem fixed_refine (ρ : Representation ℂ (GL ι F) V) {k k' m : ℕ} {b : ι → Fin k} {i : Fin k}
    {b' : {j // b j = i} → Fin k'} {c : ι → Fin m} (h1 : ∀ j l, b j < b l → c j < c l)
    (h2 : ∀ j l (hj : b j = i) (hl : b l = i), (c j < c l ↔ b' ⟨j, hj⟩ < b' ⟨l, hl⟩) ∧
        (c j = c l ↔ b' ⟨j, hj⟩ = b' ⟨l, hl⟩))
    (h3 : ∀ j l, b j = b l → b j ≠ i → c j = c l) {v : V} (hv : v ∈ fixed ρ (unipotent F b))
    (hv' : ∀ u ∈ unipotent F b', ρ (ofLevi b (Pi.mulSingle i u) : parabolic F b) v = v) :
    v ∈ fixed ρ (unipotent F c) := by
  intro g hg
  obtain ⟨g1, g2⟩ := mem_unipotent.1 hg
  have hP : g ∈ parabolic F b := mem_parabolic.2 fun j l h => g1 j l (h1 l j h)
  have hu : toLevi b ⟨g, hP⟩ i ∈ unipotent F b' := mem_unipotent.2 ⟨fun j l h => by
      rw [toLevi_apply]
      exact g1 _ _ ((h2 _ _ l.2 j.2).1.2 h), fun j l h => by
      rw [toLevi_apply]
      refine (g2 _ _ ((h2 _ _ j.2 l.2).2.2 h)).trans ?_
      simp [Matrix.one_apply, Subtype.ext_iff]⟩
  have hl : toLevi b ⟨g, hP⟩ = Pi.mulSingle i (toLevi b ⟨g, hP⟩ i) := by
    funext a
    rcases eq_or_ne a i with rfl | ha
    · simp
    · rw [Pi.mulSingle_eq_of_ne ha]
      refine Units.ext (Matrix.ext fun j l => ?_)
      rw [toLevi_apply]
      refine (g2 _ _ (h3 _ _ (j.2.trans l.2.symm) (by rw [j.2]; exact ha))).trans ?_
      simp [Matrix.one_apply, Subtype.ext_iff]
  have h4 := act_eq (toLevi_ofLevi b) ρ ⟨g, hP⟩ hv
  rw [hl] at h4
  exact h4.trans (hv' _ hu)

/-- Certificate for `grp.finite-linear.cuspidal-support.proof`. Let `V` be an irreducible
representation of `GL_n(F)` for a finite field `F`. (a) There are a sum `n = n_1 + ⋯ + n_k`, given
by the map `b` to the blocks, and cuspidal irreducible representations `W_i` of the groups
`GL_{n_i}(F)`, such that `V` is isomorphic to a subrepresentation of `Ind_P^G (W_1 ⊗ ⋯ ⊗ W_k)`.
(b) `V` is cuspidal if and only if it is not isomorphic to a subrepresentation of `Ind_P^G W` for
any proper `P` and any irreducible representation `W` of its Levi subgroup. -/
theorem cuspidalSupport [Finite F] {n : ℕ} [NeZero n] (ρ : Representation ℂ (GL (Fin n) F) V)
    [hρ : IsIrreducible ρ] :
    (∃ (k : ℕ) (b : Fin n → Fin k) (_ : Monotone b) (_ : Function.Surjective b)
      (W : Fin k → Type u) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℂ (W i))
      (_ : ∀ i, FiniteDimensional ℂ (W i)) (σ : ∀ i, Representation ℂ (GL {j // b j = i} F) (W i)),
      (∀ i, IsCuspidal (σ i)) ∧ Occurs ρ (parabolicInd b (piExternalTensor σ))) ∧
    (IsCuspidal ρ ↔ ¬ ∃ (k : ℕ) (b : Fin n → Fin k) (_ : Monotone b) (_ : Function.Surjective b)
      (_ : 2 ≤ k) (W : Type v) (_ : AddCommGroup W) (_ : Module ℂ W)
      (σ : Representation ℂ (Levi F b) W), IsIrreducible σ ∧ Occurs ρ (parabolicInd b σ)) := by
  classical
  constructor
  · -- Step 3. The greatest number of parts
    let S : Set ℕ := {k | ∃ b : Fin n → Fin k, Monotone b ∧ Function.Surjective b ∧
      fixed ρ (unipotent F b) ≠ ⊥}
    have hS1 : S.Nonempty := by
      have := hρ.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨1, fun _ => 0, monotone_const, fun a => ⟨0, Subsingleton.elim _ _⟩, fun h => hv ?_⟩
      have hmem : v ∈ fixed ρ (unipotent F fun _ : Fin n => (0 : Fin 1)) := fun u hu => by
        have : u = 1 := Units.ext (Matrix.ext fun i j => (mem_unipotent.1 hu).2 i j rfl)
        rw [this, map_one]; rfl
      rw [h] at hmem
      exact (Submodule.mem_bot ℂ).1 hmem
    have hS2 : BddAbove S := ⟨n, fun k ⟨b, _, hb, _⟩ => by
      simpa using Fintype.card_le_of_surjective b hb⟩
    obtain ⟨b, hb, hs, hfix⟩ := Nat.sSup_mem hS1 hS2
    have hmax : ∀ m ∈ S, m ≤ sSup S := fun m hm => le_csSup hS2 hm
    generalize sSup S = k at b hb hs hfix hmax
    have (i : Fin k) : Fintype (GL {j // b j = i} F) := Fintype.ofFinite _
    obtain ⟨Z, hZ, ⟨f, hf⟩, hocc⟩ := exists_occurs (toLevi_ofLevi b) ρ hfix
    obtain ⟨Y, hY, ⟨e⟩, hYZ⟩ := exists_tensor Z.toRepresentation
    refine ⟨k, b, hb, hs, fun i => (Y i).toSubmodule, inferInstance, inferInstance,
      fun i => inferInstance, fun i => (Y i).toRepresentation, fun i => ⟨hY i, ?_⟩,
      hocc.trans (occurs_ind_congr _ _ _ e)⟩
    -- Step 4. Each `W_i` is cuspidal
    intro k' b' hb' hs' hk'
    by_contra hne
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨g, hg⟩ := hYZ i
    -- a vector of `V` that is fixed by `U` and by `U'`
    let v : V := (f (g w) : V)
    have hv0 : v ≠ 0 := fun h => hw0 (hg (hf (by
      rw [map_zero, map_zero]; exact Subtype.ext h)))
    have hv : v ∈ fixed ρ (unipotent F b) := (f (g w)).2
    have hv' : ∀ u ∈ unipotent F b', ρ (ofLevi b (Pi.mulSingle i u) : parabolic F b) v = v := fun u hu => by
      have e1 : g ((Y i).toRepresentation u w) = Z.toRepresentation (Pi.mulSingle i u) (g w) :=
        IntertwiningMap.isIntertwining _ _ g u w
      rw [hw u hu] at e1
      have e2 := IntertwiningMap.isIntertwining _ _ f (Pi.mulSingle i u) (g w)
      rw [← e1] at e2
      exact (congrArg Subtype.val e2).symm
    obtain ⟨m, c, hc, hcs, hkm, c1, c3, c2⟩ := refine_sum hb hs hb' hs' hk'
    have := hmax m ⟨c, hc, hcs, fun h => hv0 ?_⟩
    · omega
    · have hmem := fixed_refine ρ c1 c2 c3 hv hv'
      rw [h] at hmem
      exact (Submodule.mem_bot ℂ).1 hmem
  · -- Step 2
    constructor
    · rintro ⟨-, h⟩ ⟨k, b, hb, hs, hk, W, _, _, σ, hσ, hocc⟩
      exact fixed_ne_bot (toLevi_ofLevi b) ρ σ hocc (h k b hb hs hk)
    · intro h
      refine ⟨hρ, fun k b hb hs hk => by_contra fun hne => h ?_⟩
      obtain ⟨Z, hZ, -, hocc⟩ := exists_occurs (toLevi_ofLevi b) ρ hne
      exact ⟨k, b, hb, hs, hk, _, inferInstance, inferInstance, Z.toRepresentation, hZ, hocc⟩

end Cuspidal

end Arche.Lessons.Blocks.CuspidalSupport
