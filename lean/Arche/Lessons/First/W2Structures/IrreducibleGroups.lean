import Arche.Lessons.First.W2Structures.Subdirect
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # Subdirectly irreducible vector spaces and finite abelian groups -/

namespace Arche.Lessons.First.W2Structures.IrreducibleGroups
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Subdirect
universe s u v w

/-! ## Step 1: congruences and subgroups -/

/-- The symbols of abelian groups. -/
inductive AbSym | zero | neg | add

/-- The signature of abelian groups. -/
def abSig : Signature := ⟨AbSym, fun | .zero => 0 | .neg => 1 | .add => 2⟩

/-- An abelian group as an algebra. -/
def abAlg (G : Type u) [AddCommGroup G] : Alg.{0,u} abSig where
  carrier := G
  op
    | .zero, _ => (0 : G)
    | .neg, a => -(show G from a (0 : Fin 1))
    | .add, a => (show G from a (0 : Fin 2)) + (show G from a (1 : Fin 2))

/-- If the congruences correspond to the members of an ordered set with a least member, so that
inclusion corresponds to the order, then the least congruence other than equality corresponds to the
least member other than the least one of all. -/
lemma irreducible_iff_of_orderIso {σ : Signature.{s}} {A : Alg.{s,u} σ} {X : Type v}
    [PartialOrder X] [OrderBot X] (e : Cong A ≃o X) :
    Irreducible A ↔ ∃ m : X, m ≠ ⊥ ∧ ∀ n, n ≠ ⊥ → m ≤ n := by
  have bot : e (eqCong A) = ⊥ :=
    le_bot_iff.mp ((e.le_symm_apply).mp (eqCong_le _))
  have ne (α : Cong A) : e α ≠ ⊥ ↔ α ≠ eqCong A := by rw [← bot, e.injective.ne_iff]
  rw [irreducible_iff_least]
  constructor
  · rintro ⟨μ, h, least⟩
    refine ⟨e μ, (ne μ).mpr h, fun n hn => ?_⟩
    obtain ⟨β, rfl⟩ := e.surjective n
    exact e.le_iff_le.mpr (least β ((ne β).mp hn))
  · rintro ⟨m, h, least⟩
    obtain ⟨μ, rfl⟩ := e.surjective m
    exact ⟨μ, (ne μ).mp h, fun β hβ => e.le_iff_le.mp (least _ ((ne β).mpr hβ))⟩

section
variable {G : Type u} [AddCommGroup G]

lemma ab_add (α : Cong (abAlg G)) {a a' b b' : G} (h : α.rel a a') (k : α.rel b b') :
    α.rel (a + b : G) (a' + b' : G) :=
  α.respects AbSym.add ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)

/-- `a α b` if and only if `a - b α 0`. -/
lemma ab_rel_iff (α : Cong (abAlg G)) (a b : G) : α.rel a b ↔ α.rel (a - b : G) (0 : G) := by
  constructor
  · intro h
    have := ab_add α h (α.equiv.refl (-b : G))
    rwa [← sub_eq_add_neg, add_neg_cancel] at this
  · intro h
    have := ab_add α h (α.equiv.refl b)
    rwa [sub_add_cancel, zero_add] at this

/-- The congruences of an abelian group correspond to its subgroups. -/
def congSubgroup : Cong (abAlg G) ≃o AddSubgroup G where
  toFun α :=
    { carrier := {a : G | α.rel a (0 : G)}
      zero_mem' := α.equiv.refl _
      add_mem' := fun {a b} h k => by
        have := ab_add α h k
        rwa [add_zero] at this
      neg_mem' := fun {a} h => by
        have := α.respects AbSym.neg (fun _ => a) (fun _ => (0 : G)) fun _ => h
        have e : α.rel (-a : G) (-0 : G) := this
        rwa [neg_zero] at e }
  invFun H :=
    { rel := fun a b : G => a - b ∈ H
      equiv := ⟨fun a : G => (sub_self a).symm ▸ H.zero_mem, fun h => sub_mem_comm_iff.mp h,
        fun {a b c : G} h k => sub_add_sub_cancel a b c ▸ H.add_mem h k⟩
      respects := fun
        | .zero, _, _, _ => (sub_self (0 : G)).symm ▸ H.zero_mem
        | .neg, a, b, h => by
          have h0 : (show G from a (0 : Fin 1)) - (show G from b (0 : Fin 1)) ∈ H := h (0 : Fin 1)
          have e (x y : G) : -x - -y = -(x - y) := by abel
          exact (e _ _).symm ▸ H.neg_mem h0
        | .add, a, b, h => by
          have h0 : (show G from a (0 : Fin 2)) - (show G from b (0 : Fin 2)) ∈ H := h (0 : Fin 2)
          have h1 : (show G from a (1 : Fin 2)) - (show G from b (1 : Fin 2)) ∈ H := h (1 : Fin 2)
          have e (x y z t : G) : x + y - (z + t) = (x - z) + (y - t) := by abel
          exact (e _ _ _ _).symm ▸ H.add_mem h0 h1 }
  left_inv α := cong_ext fun a b => (ab_rel_iff α a b).symm
  right_inv H := by
    ext a
    change a - 0 ∈ H ↔ a ∈ H
    rw [sub_zero]
  map_rel_iff' {α β} := by
    constructor
    · exact fun h a b r => (ab_rel_iff β a b).mpr (h ((ab_rel_iff α a b).mp r))
    · exact fun h a r => h a _ r
end

/-- There is a least subgroup among those other than `0`. -/
def HasLeast (G : Type u) [AddCommGroup G] : Prop :=
  ∃ M : AddSubgroup G, M ≠ ⊥ ∧ ∀ H : AddSubgroup G, H ≠ ⊥ → M ≤ H

/-- Step 1 for abelian groups. -/
lemma irreducible_iff_subgroup (G : Type u) [AddCommGroup G] :
    Irreducible (abAlg G) ↔ HasLeast G := irreducible_iff_of_orderIso congSubgroup

section
variable {R : Type v} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]

lemma mod_rel_iff (α : Cong (modAlg R M)) (a b : M) :
    α.rel a b ↔ a - b ∈ classSubmodule α := by
  have add {a a' b b' : M} (h : α.rel a a') (k : α.rel b b') : α.rel (a + b : M) (a' + b' : M) :=
    α.respects ModSym.add ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
  change _ ↔ α.rel (a - b : M) (0 : M)
  constructor
  · intro h
    have := add h (α.equiv.refl (-b : M))
    rwa [← sub_eq_add_neg, add_neg_cancel] at this
  · intro h
    have := add h (α.equiv.refl b)
    rwa [sub_add_cancel, zero_add] at this

/-- The congruences of a module correspond to its submodules. -/
noncomputable def congSubmodule : Cong (modAlg R M) ≃o Submodule R M :=
  have le (α β : Cong (modAlg R M)) : classSubmodule α ≤ classSubmodule β ↔ α ≤ β :=
    ⟨fun h a b r => (mod_rel_iff β a b).mpr (h ((mod_rel_iff α a b).mp r)),
      fun h a (r : α.rel a (0 : M)) => h a _ r⟩
  { Equiv.ofBijective classSubmodule
      ⟨fun α β e => cong_le_antisymm ((le α β).mp e.le) ((le β α).mp e.ge), fun N => by
        obtain ⟨α, h⟩ := (module_case (N : Set M)).mpr ⟨N, rfl⟩
        exact ⟨α, SetLike.coe_injective h⟩⟩ with
    map_rel_iff' := fun {α β} => le α β }
end

/-- Step 1 for modules. -/
lemma irreducible_iff_submodule (R : Type v) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    Irreducible (modAlg R M) ↔
      ∃ N : Submodule R M, N ≠ ⊥ ∧ ∀ P : Submodule R M, P ≠ ⊥ → N ≤ P :=
  irreducible_iff_of_orderIso congSubmodule

/-! ## Step 2: vector spaces -/

/-- Step 2. -/
lemma vector_space (K : Type v) [Field K] (V : Type u) [AddCommGroup V] [Module K V] [Nontrivial V] :
    Irreducible (modAlg K V) ↔ Module.rank K V = 1 := by
  rw [irreducible_iff_submodule, ← Cardinal.toNat_eq_one]
  change _ ↔ Module.finrank K V = 1
  constructor
  · rintro ⟨N, hN, least⟩
    obtain ⟨x, hx, x0⟩ := N.ne_bot_iff.mp hN
    rw [finrank_eq_one_iff_of_ne_zero x x0]
    -- otherwise there is a second line, and the two lines meet only in `0`
    by_contra k
    obtain ⟨y, hy⟩ : ∃ y, y ∉ Submodule.span K {x} := by
      by_contra t
      push Not at t
      exact k (eq_top_iff.mpr fun y _ => t y)
    have y0 : y ≠ 0 := fun e => hy (e ▸ Submodule.zero_mem _)
    have h := least (Submodule.span K {y}) (by simpa using y0) hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    have c0 : c ≠ 0 := fun e => x0 (by rw [e, zero_smul])
    refine hy (Submodule.mem_span_singleton.mpr ⟨c⁻¹, ?_⟩)
    rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  · intro h
    refine ⟨⊤, top_ne_bot, fun P hP => ?_⟩
    obtain ⟨x, hx, x0⟩ := P.ne_bot_iff.mp hP
    rw [← (finrank_eq_one_iff_of_ne_zero x x0).mp h]
    exact (Submodule.span_singleton_le_iff_mem x P).mpr hx

/-! ## Step 3: finite abelian groups -/

lemma HasLeast.congr {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)
    (h : HasLeast G) : HasLeast H := by
  obtain ⟨M, hM, least⟩ := h
  let f := e.mapAddSubgroup
  refine ⟨f M, fun k => hM (f.injective (k.trans f.map_bot.symm)), fun N hN => ?_⟩
  rw [← f.apply_symm_apply N, f.le_iff_le]
  exact least _ fun k => hN (by rw [← f.apply_symm_apply N, k, f.map_bot])

/-- The subgroups of `ℤ/p^k` are the multiples of `p^j` for `j ≤ k`. -/
lemma subgroups_zmod {p k : ℕ} (hp : p.Prime) (H : AddSubgroup (ZMod (p ^ k))) :
    ∃ j ≤ k, H = AddSubgroup.zmultiples ((p ^ j : ℕ) : ZMod (p ^ k)) := by
  let q := Int.castAddHom (ZMod (p ^ k))
  have sur : Function.Surjective q := ZMod.intCast_surjective
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
    (AddSubgroup.isAddCyclic (H.comap q))
  rw [← Int.zmultiples_natAbs] at hg
  have mem : ((p ^ k : ℕ) : ℤ) ∈ H.comap q := by
    have e : q ((p ^ k : ℕ) : ℤ) = 0 := (Int.cast_natCast _).trans (ZMod.natCast_self _)
    rw [AddSubgroup.mem_comap, e]
    exact H.zero_mem
  rw [← hg, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast] at mem
  obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow hp).mp mem
  refine ⟨j, hj, ?_⟩
  rw [← AddSubgroup.map_comap_eq_self_of_surjective sur H, ← hg, e, AddMonoidHom.map_zmultiples]
  simp [q]

/-- The multiples of `p^(k-1)` are contained in all subgroups other than `0`. -/
lemma hasLeast_zmod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : HasLeast (ZMod (p ^ k)) := by
  refine ⟨AddSubgroup.zmultiples ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)), ?_, fun H hH => ?_⟩
  · rw [Ne, AddSubgroup.zmultiples_eq_bot, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  · obtain ⟨j, hj, rfl⟩ := subgroups_zmod hp H
    have : j ≠ k := by
      rintro rfl
      exact hH (by rw [ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot])
    rw [AddSubgroup.zmultiples_le]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(p ^ (k - 1 - j) : ℕ), ?_⟩
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_add]
    congr 3
    omega

/-- Two factors with more than one element give two subgroups that meet only in `0`. -/
lemma one_factor {ι : Type w} [DecidableEq ι] {A : ι → Type v} [∀ i, AddCommGroup (A i)]
    (h : HasLeast (∀ i, A i)) {i j : ι} (hi : Nontrivial (A i)) (hj : Nontrivial (A j)) : i = j := by
  by_contra ne
  obtain ⟨M, hM, least⟩ := h
  have sub (l : ι) (hl : Nontrivial (A l)) : M ≤ (AddMonoidHom.single A l).range := by
    obtain ⟨a, a0⟩ := exists_ne (0 : A l)
    refine least _ fun k => a0 (Pi.single_injective (M := A) l ?_)
    have : Pi.single l a ∈ (AddMonoidHom.single A l).range := ⟨a, rfl⟩
    rw [k, AddSubgroup.mem_bot] at this
    rw [this, Pi.single_zero]
  refine hM ((AddSubgroup.eq_bot_iff_forall M).mpr fun x hx => funext fun l => ?_)
  by_cases hl : l = i
  · obtain ⟨b, rfl⟩ := sub j hj hx
    exact Pi.single_eq_of_ne (hl.trans_ne ne) b
  · obtain ⟨a, rfl⟩ := sub i hi hx
    exact Pi.single_eq_of_ne hl a

/-- Step 3. -/
lemma finite_group (G : Type u) [AddCommGroup G] [Finite G] :
    HasLeast G ↔ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ IsAddCyclic G ∧ Nat.card G = p ^ k := by
  classical
  constructor
  · intro h
    obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
    let f' := f.trans (DirectSum.addEquivProd fun i => ZMod (p i ^ e i))
    have h' := h.congr f'
    have non (i : ι) (hi : e i ≠ 0) : Nontrivial (ZMod (p i ^ e i)) :=
      ZMod.nontrivial_iff.mpr (Nat.one_lt_pow hi (hp i).one_lt).ne'
    have triv (i : ι) (hi : e i = 0) : Subsingleton (ZMod (p i ^ e i)) := by
      rw [hi, pow_zero]; infer_instance
    -- there is a factor with more than one element, since the group is not `0`
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra k
      push Not at k
      obtain ⟨M, hM, -⟩ := h'
      refine hM ((AddSubgroup.eq_bot_iff_forall M).mpr fun x _ => funext fun i => ?_)
      exact (triv i (k i)).elim _ _
    -- and there is only one, so the projection to it is an isomorphism
    let g : G ≃+ ZMod (p i ^ e i) := f'.trans <| AddEquiv.ofBijective
      (Pi.evalAddMonoidHom (fun i => ZMod (p i ^ e i)) i)
      ⟨fun x y (r : x i = y i) => funext fun j => by
        by_cases hj : j = i
        · subst hj; exact r
        · refine (triv j ?_).elim _ _
          by_contra k
          exact hj (one_factor h' (non j k) (non i hi)),
      fun a => ⟨Pi.single i a,
        Pi.single_eq_same (M := fun i => ZMod (p i ^ e i)) i a⟩⟩
    refine ⟨p i, e i, hp i, Nat.one_le_iff_ne_zero.mpr hi, ?_, ?_⟩
    · exact isAddCyclic_of_surjective g.symm g.symm.surjective
    · rw [Nat.card_congr g.toEquiv, Nat.card_zmod]
  · rintro ⟨p, k, hp, hk, _, e⟩
    exact ((hasLeast_zmod hp hk).congr (e ▸ zmodAddCyclicAddEquiv ‹_›))

/-! ## Step 4: the integers -/

/-- Step 4. The intersection of the subgroups `nℤ` with `n ≥ 1` is `0`. -/
lemma inter_multiples : ⨅ n : {n : ℤ // 1 ≤ n}, AddSubgroup.zmultiples n.1 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
  have h := AddSubgroup.mem_iInf.mp hx ⟨|x| + 1, by have := abs_nonneg x; omega⟩
  exact Int.eq_zero_of_abs_lt_dvd (Int.mem_zmultiples_iff.mp h) (lt_add_one _)

lemma integers_not_least : ¬ HasLeast ℤ := by
  rintro ⟨M, hM, least⟩
  refine hM (le_bot_iff.mp (inter_multiples ▸ le_iInf fun n => least _ ?_))
  rw [Ne, AddSubgroup.zmultiples_eq_bot]
  exact (Int.lt_of_lt_of_le one_pos n.2).ne'

/-- Step 4. Two subgroups of `ℤ` other than `0` do not meet only in `0`. -/
lemma integers_not_product {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    [Nontrivial G] [Nontrivial H] : IsEmpty (ℤ ≃+ G × H) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨g, g0⟩ := exists_ne (0 : G)
  obtain ⟨h, h0⟩ := exists_ne (0 : H)
  let m := e.symm (g, 0)
  let n := e.symm (0, h)
  have m0 : m ≠ 0 := fun k => g0 (congrArg Prod.fst (e.symm.map_eq_zero_iff.mp k))
  have n0 : n ≠ 0 := fun k => h0 (congrArg Prod.snd (e.symm.map_eq_zero_iff.mp k))
  -- `m n` lies in the images of `G` and of `H`
  have e1 : e (m * n) = (n • g, 0) := by
    rw [mul_comm, ← smul_eq_mul, map_zsmul, e.apply_symm_apply, Prod.smul_mk, smul_zero]
  have e2 : e (m * n) = (0, m • h) := by
    rw [← smul_eq_mul, map_zsmul, e.apply_symm_apply, Prod.smul_mk, smul_zero]
  have : e (m * n) = 0 := Prod.ext
    (show (e (m * n)).1 = 0 by rw [e2]) (show (e (m * n)).2 = 0 by rw [e1])
  exact mul_ne_zero m0 n0 (e.map_eq_zero_iff.mp this)

/-- `x.alg.structures.irreducible-groups.solution`. An abelian group, or a module, is subdirectly
irreducible exactly if it has a least nonzero subgroup, or submodule. (a) A vector space `V ≠ 0` is
subdirectly irreducible if and only if `dim V = 1`. (b) A finite abelian group is subdirectly
irreducible if and only if it is cyclic of order `p^k` with a prime `p` and `k ≥ 1`. (c) `ℤ` is not
subdirectly irreducible, and it is not isomorphic to a product of two groups with more than one
element. -/
theorem irreducible_groups :
    (∀ (G : Type u) [AddCommGroup G], Irreducible (abAlg G) ↔
      ∃ M : AddSubgroup G, M ≠ ⊥ ∧ ∀ H : AddSubgroup G, H ≠ ⊥ → M ≤ H) ∧
    (∀ (R : Type v) [Ring R] (M : Type u) [AddCommGroup M] [Module R M], Irreducible (modAlg R M) ↔
      ∃ N : Submodule R M, N ≠ ⊥ ∧ ∀ P : Submodule R M, P ≠ ⊥ → N ≤ P) ∧
    (∀ (K : Type v) [Field K] (V : Type u) [AddCommGroup V] [Module K V] [Nontrivial V],
      Irreducible (modAlg K V) ↔ Module.rank K V = 1) ∧
    (∀ (G : Type u) [AddCommGroup G] [Finite G], Irreducible (abAlg G) ↔
      ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ IsAddCyclic G ∧ Nat.card G = p ^ k) ∧
    ¬ Irreducible (abAlg ℤ) ∧
    ∀ (G : Type u) (H : Type v) [AddCommGroup G] [AddCommGroup H] [Nontrivial G] [Nontrivial H],
      IsEmpty (ℤ ≃+ G × H) :=
  ⟨fun G _ => irreducible_iff_subgroup G, fun R _ M _ _ => irreducible_iff_submodule R M,
    fun K _ V _ _ _ => vector_space K V,
    fun G _ _ => (irreducible_iff_subgroup G).trans (finite_group G),
    fun h => integers_not_least ((irreducible_iff_subgroup ℤ).mp h),
    fun _ _ _ _ _ _ => integers_not_product⟩

end Arche.Lessons.First.W2Structures.IrreducibleGroups
