import Arche.Lessons.Nilpotent.FittingSolvable
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-!
# The finite solvable groups whose Fitting subgroup has four elements
-/

namespace Arche.Lessons.Next.N11Quiet.FourElements

open Subgroup Equiv
open Nilpotent.Fitting (fittingSubgroup)

variable {G : Type*} [Group G]

/-- The group `C₂ × C₂`. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The group `C₄`. -/
abbrev Four := Multiplicative (ZMod 4)

/-! ### Groups with four elements and their automorphisms -/

/-- A group with four elements that is not cyclic is `C₂ × C₂`. -/
theorem klein_of_not_cyclic {F : Type*} [Group F] (h : Nat.card F = 4) (hc : ¬ IsCyclic F) :
    IsKleinFour F := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨h, ?_⟩
  have two : ∀ g : F, g ^ 2 = 1 := by
    intro g
    have hd : orderOf g ∣ 2 ^ 2 := by simpa [h] using orderOf_dvd_natCard g
    obtain ⟨k, hk, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    apply orderOf_dvd_iff_pow_eq_one.mp
    interval_cases k
    · simp [hg]
    · simp [hg]
    · exact (hc (isCyclic_of_orderOf_eq_card g (by rw [hg, h]; norm_num))).elim
  rcases (Nat.dvd_prime Nat.prime_two).mp (Monoid.exponent_dvd_of_forall_pow_eq_one two) with e | e
  · have := Monoid.exp_eq_one_iff.mp e
    rw [Nat.card_unique] at h
    omega
  · exact e

/-- An automorphism of `C₂ × C₂` is a permutation that fixes `e`; there are six. -/
theorem card_aut_klein : Nat.card (MulAut Klein) = 6 := by
  have e : MulAut Klein ≃ {f : Perm Klein // f 1 = 1} :=
    { toFun := fun f => ⟨f.toEquiv, map_one f⟩
      invFun := fun f => IsKleinFour.mulEquiv f.1 f.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- `Aut(C₂ × C₂)` has at most one subgroup with three and one with six elements. -/
theorem unique_subgroup {A B : Subgroup (MulAut Klein)} (h : Nat.card A = Nat.card B)
    (h' : Nat.card A = 3 ∨ Nat.card A = 6) : A = B := by
  have : Finite (MulAut Klein) := Nat.finite_of_card_ne_zero (by rw [card_aut_klein]; norm_num)
  rcases h' with h3 | h6
  · have hB : B.index = 2 := by
      have := B.card_mul_index
      rw [card_aut_klein, ← h, h3] at this
      omega
    refine eq_of_le_of_card_ge (fun a ha => ?_) h.ge
    have one : a ^ 3 = 1 := by
      have := pow_card_eq_one' (x := (⟨a, ha⟩ : A))
      rw [h3] at this
      exact congrArg Subtype.val this
    have : a = (a ^ 2) ^ 2 := by rw [← pow_mul, pow_succ a 3, one, one_mul]
    rw [this]
    exact sq_mem_of_index_two hB _
  · rw [eq_top_of_card_eq A (h6.trans card_aut_klein.symm),
      eq_top_of_card_eq B (h.symm.trans (h6.trans card_aut_klein.symm))]

/-! ### Conjugation on `F` -/

section Normal

variable (F : Subgroup G) [F.Normal]

/-- The kernel of the conjugation action on `F` is `C_G(F)`. -/
theorem ker_conj : (MulAut.conjNormal : G →* MulAut F).ker = centralizer (F : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, mem_centralizer_iff, MulEquiv.ext_iff]
  constructor
  · intro h f hf
    have := congrArg Subtype.val (h ⟨f, hf⟩)
    rw [MulAut.conjNormal_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · rintro h ⟨f, hf⟩
    apply Subtype.ext
    rw [MulAut.conjNormal_apply]
    exact mul_inv_eq_iff_eq_mul.mpr (h f hf).symm

/-- `G/F` is isomorphic to a subgroup of `Aut(F)`, so its order divides that of `Aut(F)`. -/
theorem index_dvd (self : centralizer (F : Set G) = F) : F.index ∣ Nat.card (MulAut F) := by
  have h := index_ker (MulAut.conjNormal : G →* MulAut F)
  rw [ker_conj, self] at h
  exact h ▸ card_subgroup_dvd_card _

/-- Step 3, and the first sentence of Step 4: `G` is the semidirect product of `F` with a subgroup
of `Aut(F)`, acting as this subgroup. -/
theorem splits [Finite G] (e : F ≃* Klein) (self : centralizer (F : Set G) = F)
    (hG : Nat.card G = 12 ∨ Nat.card G = 24) :
    ∃ A : Subgroup (MulAut Klein), 4 * Nat.card A = Nat.card G ∧
      Nonempty (G ≃* Klein ⋊[A.subtype] A) := by
  classical
  have cardF : Nat.card F = 4 := (Nat.card_congr e.toEquiv).trans IsKleinFour.card_four
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- The Sylow subgroup `P` has three elements.
  let P : Sylow 3 G := default
  have cardP : Nat.card P = 3 := by
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have h1 : 3 ∣ Nat.card P := P.dvd_card_of_dvd_card (by rcases hG with h | h <;> norm_num [h])
    have h2 : Nat.card P ∣ 24 :=
      (card_subgroup_dvd_card (P : Subgroup G)).trans (by rcases hG with h | h <;> norm_num [h])
    have : Nat.card P ≤ 24 := Nat.le_of_dvd (by norm_num) h2
    have : k < 3 := by
      by_contra! hk3
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) hk3
      omega
    rw [hk] at h1 h2 ⊢
    interval_cases k
    · exact absurd h1 (by norm_num)
    · norm_num
    · exact absurd h2 (by norm_num)
  have disjoint : Disjoint F (P : Subgroup G) :=
    disjoint_of_coprime_natCard (by rw [cardF, cardP]; norm_num)
  -- `P` does not act trivially on `F`.
  have notTrivial : ¬ (P : Subgroup G) ≤ centralizer (F : Set G) := by
    intro h
    rw [self] at h
    have := card_dvd_of_le h
    rw [cardP, cardF] at this
    omega
  -- So no element of `F` other than `e` commutes with `P`.
  have moves : ∀ f ∈ F, (∀ g ∈ (P : Subgroup G), g * f = f * g) → f = 1 := by
    intro f hf comm
    by_contra hne
    apply notTrivial
    let act : MulAction P F :=
      MulAction.compHom F ((MulAut.conjNormal : G →* MulAut F).comp (P : Subgroup G).subtype)
    have smul (g : P) (u : F) : ((g • u : F) : G) = g * u * (g : G)⁻¹ :=
      MulAut.conjNormal_apply (g : G) u
    have hmod := P.isPGroup.card_modEq_card_fixedPoints F
    have h1 : (1 : F) ∈ MulAction.fixedPoints P F := fun g => Subtype.ext (by simp [smul])
    have h2 : (⟨f, hf⟩ : F) ∈ MulAction.fixedPoints P F := fun g => Subtype.ext (by
      rw [smul]; exact mul_inv_eq_iff_eq_mul.mpr (comm g g.2))
    have hlt : 1 < Nat.card (MulAction.fixedPoints P F) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      exact ⟨⟨1, h1⟩, ⟨_, h2⟩, fun h => hne (by
        simpa using (congrArg (fun z => ((z.1 : F) : G)) h).symm)⟩
    have hle : Nat.card (MulAction.fixedPoints P F) ≤ Nat.card F :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [cardF] at hmod hle
    have hall : Nat.card (MulAction.fixedPoints P F) = Nat.card F := by
      rw [cardF]
      have : 4 % 3 = Nat.card (MulAction.fixedPoints P F) % 3 := hmod
      omega
    have all : MulAction.fixedPoints P F = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
        rw [Set.ncard_univ, ← hall, Nat.card_coe_set_eq])
    intro g hg
    rw [mem_centralizer_iff]
    intro u hu
    have h : (⟨u, hu⟩ : F) ∈ MulAction.fixedPoints P F := all ▸ Set.mem_univ _
    have := congrArg Subtype.val (h ⟨g, hg⟩)
    rw [smul] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  -- `FP` is normal in `G`: `FP/F` is the subgroup with three elements of a group of order 3 or 6.
  have normalFP : (F ⊔ (P : Subgroup G)).Normal := by
    have h12 : 12 ∣ Nat.card (F ⊔ (P : Subgroup G) : Subgroup G) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 4 3 by norm_num)
        (cardF.symm.dvd.trans (card_dvd_of_le le_sup_left))
        (cardP.symm.dvd.trans (card_dvd_of_le le_sup_right))
    have hmul := (F ⊔ (P : Subgroup G)).card_mul_index
    obtain ⟨m, hm⟩ := h12
    rw [hm] at hmul
    have : m * (F ⊔ (P : Subgroup G)).index = 1 ∨ m * (F ⊔ (P : Subgroup G)).index = 2 := by
      rw [mul_assoc] at hmul
      omega
    have hd : (F ⊔ (P : Subgroup G)).index ∣ 2 := by
      rcases this with h | h
      · exact (Dvd.intro_left _ h).trans (by norm_num)
      · exact Dvd.intro_left _ h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · rw [index_eq_one.mp h]; infer_instance
    · exact normal_of_index_eq_two h
  -- The Frattini argument: `G = FP · N_G(P) = F · N_G(P)`.
  let K : Subgroup G := normalizer ((P : Subgroup G) : Set G)
  have product : F ⊔ K = ⊤ := by
    have h : K ⊔ (F ⊔ (P : Subgroup G)) = ⊤ := P.normalizer_sup_eq_top' le_sup_right
    refine top_le_iff.mp (h ▸ sup_le le_sup_right (sup_le le_sup_left ?_))
    exact le_normalizer.trans le_sup_right
  -- `F ∩ N_G(P) = 1`: the commutator of `f` and `g` lies in `F` and in `P`.
  have meet : Disjoint F K := by
    rw [disjoint_def]
    intro f hf hK
    refine moves f hf fun g hg => ?_
    have inF : f⁻¹ * g⁻¹ * f * g ∈ F := by
      have := mul_mem (inv_mem hf) (‹F.Normal›.conj_mem f hf g⁻¹)
      simpa [mul_assoc] using this
    have inP : f⁻¹ * g⁻¹ * f * g ∈ (P : Subgroup G) := by
      have := (mem_normalizer_iff.mp (inv_mem hK) g⁻¹).mp (inv_mem hg)
      simpa using mul_mem this hg
    have one := disjoint_def.mp disjoint inF inP
    calc g * f = g * f * (f⁻¹ * g⁻¹ * f * g) := by rw [one, mul_one]
      _ = f * g := by group
  have compl : F.IsComplement' K := isComplement'_of_disjoint_and_mul_eq_univ meet (by
    rw [← normal_mul, product, coe_top])
  -- `K` acts on `F` without a kernel.
  let φ : K →* MulAut F := F.normalizerMonoidHom.comp (inclusion (F.normalizer_eq_top ▸ le_top))
  have faithful : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro k hk
    have inC : (k : G) ∈ centralizer (F : Set G) := by
      rw [← ker_conj, MonoidHom.mem_ker]
      exact MulEquiv.ext fun u => Subtype.ext
        (congrArg Subtype.val (DFunLike.congr_fun hk u))
    rw [self] at inC
    exact Subtype.ext (disjoint_def.mp meet inC k.2)
  let ψ : K →* MulAut Klein := (MulAut.congr e).toMonoidHom.comp φ
  have hψ : Function.Injective ψ := (MulAut.congr e).injective.comp faithful
  refine ⟨ψ.range, ?_, ⟨(SemidirectProduct.mulEquivSubgroup compl).symm.trans
    (SemidirectProduct.congr e (MonoidHom.ofInjective hψ) fun k => ?_)⟩⟩
  · rw [← Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv, ← cardF, compl.card_mul_card]
  · refine MulEquiv.ext fun u => ?_
    change e (φ k u) = MulAut.congr e (φ k) (e u)
    simp

end Normal

/-! ### The cases -/

section Cases

variable [Finite G]

omit [Finite G] in
theorem self_centralising [Group.IsSolvable G] (h : Nat.card (fittingSubgroup G) = 4) :
    centralizer (fittingSubgroup G : Set G) = fittingSubgroup G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have comm : IsMulCommutative (fittingSubgroup G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [h]; norm_num)
  exact le_antisymm Nilpotent.FittingSolvable.centralizer_le_fittingSubgroup
    (le_centralizer_iff_isMulCommutative.mpr comm)

/-- A group of order four or eight is nilpotent, so it equals its Fitting subgroup. -/
theorem top_of_small (h : Nat.card G = 4 ∨ Nat.card G = 8) : fittingSubgroup G = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nilpotent.Fitting.fittingSubgroup_eq_top_iff]
  rcases h with h | h
  · exact (IsPGroup.of_card (p := 2) (n := 2) (by rw [h]; norm_num)).isNilpotent
  · exact (IsPGroup.of_card (p := 2) (n := 3) (by rw [h]; norm_num)).isNilpotent

/-- Step 1: if `F` is cyclic, then `G` is `C₄`. -/
theorem cyclic_case [Group.IsSolvable G] (h : Nat.card (fittingSubgroup G) = 4)
    (hc : IsCyclic (fittingSubgroup G)) : Nonempty (G ≃* Four) := by
  have := Nilpotent.Fitting.fittingSubgroup_characteristic (G := G)
  have hd := index_dvd _ (self_centralising h)
  have h2 : Nat.totient 4 = 2 := by decide
  rw [IsCyclic.card_mulAut, h, h2] at hd
  have hmul := (fittingSubgroup G).card_mul_index
  have top : fittingSubgroup G = ⊤ := top_of_small (by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with i | i <;> rw [i, h] at hmul <;> omega)
  rw [top] at h hc
  rw [card_top] at h
  have : IsCyclic G := isCyclic_of_surjective _ (topEquiv (G := G)).surjective
  exact ⟨mulEquivOfCyclicCardEq (by rw [h]; simp)⟩

/-- Step 2: if `F` is not cyclic, then `G` is `C₂ × C₂` or has twelve or twenty-four elements. -/
theorem klein_case [Group.IsSolvable G] (h : Nat.card (fittingSubgroup G) = 4)
    (hc : ¬ IsCyclic (fittingSubgroup G)) :
    Nonempty (G ≃* Klein) ∨ Nat.card G = 12 ∨ Nat.card G = 24 := by
  have := Nilpotent.Fitting.fittingSubgroup_characteristic (G := G)
  have := klein_of_not_cyclic h hc
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := fittingSubgroup G) (G₂ := Klein)
  have hd := index_dvd _ (self_centralising h)
  rw [Nat.card_congr (MulAut.congr e).toEquiv, card_aut_klein] at hd
  have hmul := (fittingSubgroup G).card_mul_index
  rw [h] at hmul
  have hle := Nat.le_of_dvd (by norm_num) hd
  have small (h' : Nat.card G = 4 ∨ Nat.card G = 8) : Nat.card G = 4 := by
    rw [top_of_small h', card_top] at h
    exact h
  generalize (fittingSubgroup G).index = i at hd hmul hle
  interval_cases i
  · omega
  · left
    have top := top_of_small (G := G) (by omega)
    exact ⟨topEquiv.symm.trans ((MulEquiv.subgroupCongr top).symm.trans e)⟩
  · have := small (by omega)
    omega
  · omega
  · omega
  · omega
  · omega

/-- Step 4: there is at most one group of order 12 and at most one of order 24. -/
theorem at_most_one {H : Type*} [Group H] [Finite H] [Group.IsSolvable G] [Group.IsSolvable H]
    (hG : Nat.card (fittingSubgroup G) = 4) (cG : ¬ IsCyclic (fittingSubgroup G))
    (hH : Nat.card (fittingSubgroup H) = 4) (cH : ¬ IsCyclic (fittingSubgroup H))
    (same : Nat.card G = Nat.card H) (order : Nat.card G = 12 ∨ Nat.card G = 24) :
    Nonempty (G ≃* H) := by
  have := Nilpotent.Fitting.fittingSubgroup_characteristic (G := G)
  have := Nilpotent.Fitting.fittingSubgroup_characteristic (G := H)
  have := klein_of_not_cyclic hG cG
  have := klein_of_not_cyclic hH cH
  obtain ⟨e⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := fittingSubgroup G) (G₂ := Klein)
  obtain ⟨e'⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := fittingSubgroup H) (G₂ := Klein)
  obtain ⟨A, hA, ⟨a⟩⟩ := splits _ e (self_centralising hG) order
  obtain ⟨B, hB, ⟨b⟩⟩ := splits _ e' (self_centralising hH) (same ▸ order)
  obtain rfl : A = B := unique_subgroup (by omega) (by omega)
  exact ⟨a.trans b.symm⟩

end Cases

/-! ### The groups `S₄` and `A₄` -/

abbrev S4 := Perm (Fin 4)
abbrev A4 := alternatingGroup (Fin 4)

/-- `V = {e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}`, on the points `0, 1, 2, 3`. -/
def V : Subgroup S4 where
  carrier := {s | s = 1 ∨ s = swap 0 1 * swap 2 3 ∨ s = swap 0 2 * swap 1 3 ∨
    s = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  inv_mem' := by
    rintro _ (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

theorem mem_V {s : S4} : s ∈ V ↔ s = 1 ∨ s = swap 0 1 * swap 2 3 ∨ s = swap 0 2 * swap 1 3 ∨
    s = swap 0 3 * swap 1 2 := Iff.rfl

instance : DecidablePred (· ∈ V) := fun _ => decidable_of_iff _ mem_V.symm

theorem card_V : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem sq_V {s : S4} (h : s ∈ V) : s ^ 2 = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

instance normal_V : V.Normal where
  conj_mem := by
    simp only [mem_V]
    rintro _ (rfl | rfl | rfl | rfl) <;> decide

theorem V_le : V ≤ A4 := by
  rintro _ (rfl | rfl | rfl | rfl) <;> rw [Perm.mem_alternatingGroup] <;> decide

/-- `V` inside `A₄`. -/
def VA : Subgroup A4 := V.subgroupOf A4

instance normal_VA : VA.Normal := normal_subgroupOf

theorem card_VA : Nat.card VA = 4 :=
  (Nat.card_congr (subgroupOfEquivOfLe V_le).toEquiv).trans card_V

theorem card_S4 : Nat.card S4 = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; decide

theorem card_A4 : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; decide

theorem isPGroup_of_card_four {H : Type*} [Group H] (h : Nat.card H = 4) : IsPGroup 2 H :=
  IsPGroup.of_card (n := 2) (by rw [h]; norm_num)

instance solvable_A4 : Group.IsSolvable A4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsMulCommutative VA :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [card_VA]; norm_num)
  have index : Nat.card (A4 ⧸ VA) = 3 := by
    have := VA.card_mul_index
    rw [card_VA, card_A4, index_eq_card] at this
    omega
  have : IsCyclic (A4 ⧸ VA) := isCyclic_of_prime_card index
  exact Group.isSolvable_of_subgroup_quotient VA

instance solvable_S4 : Group.IsSolvable S4 := by
  refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 4)).subtype Perm.sign ?_
  rw [range_subtype]
  exact le_rfl

/-- The elements `(1 2 3)` and `(1 2)(3 4)`. -/
def c : S4 := swap 0 1 * swap 1 2
def d : S4 := swap 0 1 * swap 2 3

theorem order_c : orderOf c = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

theorem order_d : orderOf d = 2 := orderOf_eq_prime (by decide) (by decide)

theorem not_commute : ¬ Commute c d := by
  unfold Commute SemiconjBy
  decide

theorem c_mem : c ∈ A4 := by rw [Perm.mem_alternatingGroup]; decide

/-- `(1 2 3)` and `(1 2)(3 4)` are not both in the image of a nilpotent group. -/
theorem not_nilpotent {N : Type*} [Group N] (hN : Group.IsNilpotent N) (f : N →* S4)
    (hf : Function.Injective f) (u v : N) (hu : f u = c) (hv : f v = d) : False := by
  have cop : (orderOf u).Coprime (orderOf v) := by
    rw [← orderOf_injective f hf u, ← orderOf_injective f hf v, hu, hv, order_c, order_d]
    norm_num
  have h := (Group.IsNilpotent.commute_of_orderOf_coprime cop).map f
  rw [hu, hv] at h
  exact not_commute h

/-- A normal subgroup of `S₄` does not have eight elements: it would contain every transposition,
and so `(1 2 3)`. -/
theorem not_eight (N : Subgroup S4) [N.Normal] : Nat.card N ≠ 8 := by
  intro h
  have index : N.index = 3 := by
    have := N.card_mul_index
    rw [h, card_S4] at this
    omega
  have three (s : S4) (hs : s ^ 3 = s) : s ∈ N := by
    have := pow_index_mem N s
    rwa [index, hs] at this
  have hc : c ∈ N := mul_mem (three _ (by decide)) (three _ (by decide))
  have := orderOf_dvd_natCard (⟨c, hc⟩ : N)
  rw [Subgroup.orderOf_mk, order_c, h] at this
  omega

/-- `F(S₄) = V`. -/
theorem fitting_S4 : fittingSubgroup S4 = V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Nilpotent.Fitting.fittingSubgroup_characteristic (G := S4)
  have le : V ≤ fittingSubgroup S4 := Nilpotent.Fitting.le_fittingSubgroup V normal_V
    (isPGroup_of_card_four card_V).isNilpotent
  refine (eq_of_le_of_card_ge le ?_).symm
  have h4 := card_dvd_of_le le
  have hmul := (fittingSubgroup S4).card_mul_index
  have h8 := not_eight (fittingSubgroup S4)
  rw [card_V] at h4 ⊢
  rw [card_S4] at hmul
  by_contra! big
  -- The order is 12 or 24, so the index is at most two and `(1 2 3)` lies in the subgroup.
  have small : (fittingSubgroup S4).index = 1 ∨ (fittingSubgroup S4).index = 2 := by
    obtain ⟨m, hm⟩ := h4
    rw [hm] at hmul big h8
    generalize (fittingSubgroup S4).index = i at hmul
    have h6 : m * i = 6 := by rw [mul_assoc] at hmul; omega
    have : m ≤ 6 := Nat.le_of_dvd (by norm_num) (Dvd.intro _ h6)
    interval_cases m <;> omega
  have hc : c ∈ fittingSubgroup S4 := by
    have hs : c ^ 2 ∈ fittingSubgroup S4 := by
      rcases small with h | h
      · rw [index_eq_one.mp h]; exact mem_top _
      · exact sq_mem_of_index_two h c
    have : c = (c ^ 2) ^ 2 := by decide
    rw [this]
    exact pow_mem hs 2
  exact not_nilpotent Nilpotent.Fitting.fittingSubgroup_isNilpotent (fittingSubgroup S4).subtype
    (subtype_injective _) ⟨c, hc⟩ ⟨d, le (Or.inr (Or.inl rfl))⟩ rfl rfl

/-- `F(A₄) = V`. -/
theorem fitting_A4 : fittingSubgroup A4 = VA := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have le : VA ≤ fittingSubgroup A4 := Nilpotent.Fitting.le_fittingSubgroup VA normal_VA
    (isPGroup_of_card_four card_VA).isNilpotent
  refine (eq_of_le_of_card_ge le ?_).symm
  have h4 := card_dvd_of_le le
  have h12 := card_subgroup_dvd_card (fittingSubgroup A4)
  rw [card_VA] at h4 ⊢
  rw [card_A4] at h12
  by_contra! big
  have all : Nat.card (fittingSubgroup A4) = Nat.card A4 := by
    rw [card_A4]
    have := Nat.le_of_dvd (by norm_num) h12
    interval_cases Nat.card (fittingSubgroup A4) <;> omega
  have nil := Nilpotent.Fitting.fittingSubgroup_eq_top_iff.mp (eq_top_of_card_eq _ all)
  exact not_nilpotent nil A4.subtype (subtype_injective _) ⟨c, c_mem⟩
    ⟨d, V_le (Or.inr (Or.inl rfl))⟩ rfl rfl

theorem not_cyclic_V : ¬ IsCyclic V := by
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V)
  have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (sq_V g.2))
  rw [hg, card_V] at this
  omega

theorem not_cyclic_VA : ¬ IsCyclic VA := fun h =>
  have : IsCyclic (V.subgroupOf A4) := h
  not_cyclic_V (isCyclic_of_surjective _ (subgroupOfEquivOfLe V_le).surjective)

/-! ### The answer -/

/-- An isomorphism carries the Fitting subgroup into the Fitting subgroup. -/
theorem card_fitting_le {H : Type*} [Group H] [Finite G] [Finite H] (e : G ≃* H) :
    Nat.card (fittingSubgroup G) ≤ Nat.card (fittingSubgroup H) := by
  have := Nilpotent.Fitting.fittingSubgroup_characteristic (G := G)
  have := Nilpotent.Fitting.fittingSubgroup_isNilpotent (G := G)
  have f := (fittingSubgroup G).equivMapOfInjective e.toMonoidHom e.injective
  have le : (fittingSubgroup G).map e.toMonoidHom ≤ fittingSubgroup H :=
    Nilpotent.Fitting.le_fittingSubgroup _ (Normal.map inferInstance e.toMonoidHom e.surjective)
      (Group.nilpotent_of_mulEquiv f)
  exact (Nat.card_congr f.toEquiv).trans_le (card_le_of_le le)

/-- Isomorphic finite groups have Fitting subgroups of the same order. -/
theorem card_fitting_congr {H : Type*} [Group H] [Finite G] [Finite H] (e : G ≃* H) :
    Nat.card (fittingSubgroup G) = Nat.card (fittingSubgroup H) :=
  le_antisymm (card_fitting_le e) (card_fitting_le e.symm)

/-- Certifies `x.grp.quiet.four-elements` by `x.grp.quiet.four-elements.solution`. -/
theorem answer :
    (∀ (G : Type*) [Group G] [Finite G],
      (Group.IsSolvable G ∧ Nat.card (fittingSubgroup G) = 4) ↔
        Nonempty (G ≃* Four) ∨ Nonempty (G ≃* Klein) ∨ Nonempty (G ≃* A4) ∨ Nonempty (G ≃* S4)) ∧
    (fittingSubgroup A4 = VA ∧ fittingSubgroup S4 = V) ∧
    (IsEmpty (Four ≃* Klein) ∧ IsEmpty (Four ≃* A4) ∧ IsEmpty (Four ≃* S4) ∧
      IsEmpty (Klein ≃* A4) ∧ IsEmpty (Klein ≃* S4) ∧ IsEmpty (A4 ≃* S4)) := by
  have card4 : Nat.card Four = 4 := by simp
  have cardK : Nat.card Klein = 4 := IsKleinFour.card_four
  refine ⟨fun G _ _ => ⟨?_, ?_⟩, ⟨fitting_A4, fitting_S4⟩, ?_⟩
  · rintro ⟨_, h⟩
    by_cases hc : IsCyclic (fittingSubgroup G)
    · exact Or.inl (cyclic_case h hc)
    · rcases klein_case h hc with e | h12 | h24
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl (at_most_one h hc (by rw [fitting_A4, card_VA])
          (by rw [fitting_A4]; exact not_cyclic_VA) (h12.trans card_A4.symm) (Or.inl h12))))
      · exact Or.inr (Or.inr (Or.inr (at_most_one h hc (by rw [fitting_S4, card_V])
          (by rw [fitting_S4]; exact not_cyclic_V) (h24.trans card_S4.symm) (Or.inr h24))))
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective, by
        rw [card_fitting_congr e, top_of_small (Or.inl card4), card_top, card4]⟩
    · exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective, by
        rw [card_fitting_congr e, top_of_small (Or.inl cardK), card_top, cardK]⟩
    · exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective, by
        rw [card_fitting_congr e, fitting_A4, card_VA]⟩
    · exact ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective, by
        rw [card_fitting_congr e, fitting_S4, card_V]⟩
  · have ne {A B : Type} [Group A] [Group B] (h : Nat.card A ≠ Nat.card B) : IsEmpty (A ≃* B) :=
      ⟨fun e => h (Nat.card_congr e.toEquiv)⟩
    refine ⟨⟨fun e => ?_⟩, ne ?_, ne ?_, ne ?_, ne ?_, ne ?_⟩
    · exact IsKleinFour.not_isCyclic (G := Klein) (isCyclic_of_surjective _ e.surjective)
    all_goals simp only [card4, cardK, card_A4, card_S4]; norm_num

end Arche.Lessons.Next.N11Quiet.FourElements
