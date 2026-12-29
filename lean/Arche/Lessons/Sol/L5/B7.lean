import Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Worked solutions of the exercises `x.grp.extensions.characters.11` to `18`.

In this file a "complete list" of irreducible representations of `G` is a finite family of
representations on coordinate spaces that are irreducible, pairwise non-isomorphic, and meet every
irreducible representation on a coordinate space. The degrees of the irreducible characters are the
dimensions in such a list.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Sol.L5.B7
open Module Representation Finset
open scoped ComplexConjugate
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared (ip)
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared (perm)
open Arche.Lessons.GroupProofs.ExtensionsCharacters2

universe u

/-! ### Complete lists -/

structure Complete {G : Type u} [Group G] {r : ℕ} (d : Fin r → ℕ)
    (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)) : Prop where
  irr : ∀ j, IsIrreducible (τ j)
  sep : ∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j
  all : ∀ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ → ∃ j, Nonempty (σ.Equiv (τ j))

lemma complete_exists (G : Type u) [Group G] [Finite G] :
    ∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)), Complete d τ := by
  have := Fintype.ofFinite G
  obtain ⟨r, d, τ, -, irr, sep, all⟩ := CharacterDetermines.list_exists (G := G)
  exact ⟨r, d, τ, irr, sep, fun n σ hσ => all ⟨n, σ, hσ⟩⟩

lemma sum_sq {G : Type u} [Group G] [Fintype G] {r : ℕ} {d : Fin r → ℕ}
    {τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)} (h : Complete d τ) :
    ∑ j, d j ^ 2 = Fintype.card G := by
  have e := (PermutationCharacter.regular_expansion τ h.irr h.sep h.all 1).symm.trans
    (PermutationCharacter.regular_values G).1
  have deg (j) : (τ j).character 1 = (d j : ℂ) := by
    rw [character, map_one, LinearMap.trace_one, finrank_fin_fun]
  simp_rw [deg, finrank_fin_fun, ← pow_two] at e
  exact_mod_cast e

lemma deg_pos {G : Type u} [Group G] {r : ℕ} {d : Fin r → ℕ}
    {τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)} (h : Complete d τ) (j : Fin r) : 0 < d j := by
  have := Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.nontrivial (h.irr j)
  rcases Nat.eq_zero_or_pos (d j) with e | e
  · have : IsEmpty (Fin (d j)) := by rw [e]; infer_instance
    exact absurd ‹Nontrivial (Fin (d j) → ℂ)› (not_nontrivial _)
  · exact e

lemma card_homs (G : Type u) [Group G] [Finite G] :
    Nat.card (G →* ℂˣ) = (commutator G).index := by
  rw [Nat.card_congr (Group.Abelianization.lift (G := G) (A := ℂˣ)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  rfl

/-- The one-dimensional representation given by a homomorphism to `ℂˣ`. -/
def oneRep {G : Type u} [Group G] (l : G →* ℂˣ) : Representation ℂ G (Fin 1 → ℂ) where
  toFun g := (l g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp [mul_smul, smul_comm (l g : ℂ)]

lemma oneRep_apply {G : Type u} [Group G] (l : G →* ℂˣ) (g : G) (v : Fin 1 → ℂ) :
    oneRep l g v = (l g : ℂ) • v := rfl

lemma ones {G : Type u} [Group G] [Finite G] {r : ℕ} {d : Fin r → ℕ}
    {τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)} (h : Complete d τ) :
    Nat.card {j // d j = 1} = (commutator G).index := by
  rw [← card_homs]
  have key (j : {j // d j = 1}) : ∃ l : G →* ℂˣ, ∀ g v, τ j.1 g v = (l g : ℂ) • v := by
    have : Subsingleton (Fin (d j.1)) := by rw [j.2]; infer_instance
    let i0 : Fin (d j.1) := ⟨0, by rw [j.2]; exact one_pos⟩
    let one : Fin (d j.1) → ℂ := fun _ => 1
    have span (v : Fin (d j.1) → ℂ) : v = v i0 • one := by
      funext i
      rw [Subsingleton.elim i i0]; simp [one]
    have act (g : G) (v : Fin (d j.1) → ℂ) : τ j.1 g v = (τ j.1 g one i0) • v := by
      conv_lhs => rw [span v]
      rw [map_smul]
      funext i
      rw [Subsingleton.elim i i0]; simp [mul_comm]
    let l : G →* ℂ :=
      { toFun := fun g => τ j.1 g one i0
        map_one' := by simp [one]
        map_mul' := fun g h => by
          rw [map_mul, Module.End.mul_apply, act g]; rfl }
    exact ⟨l.toHomUnits, fun g v => act g v⟩
  choose L hL using key
  have nz (j : {j // d j = 1}) : ∃ v : Fin (d j.1) → ℂ, v ≠ 0 := by
    have : Nonempty (Fin (d j.1)) := ⟨⟨0, by rw [j.2]; exact one_pos⟩⟩
    exact exists_ne 0
  have cancel {n : ℕ} {a b : ℂˣ} {v : Fin n → ℂ} (hv : v ≠ 0) (e : (a : ℂ) • v = (b : ℂ) • v) : a = b :=
    Units.ext (smul_left_injective ℂ hv e)
  refine Nat.card_eq_of_bijective L ⟨fun i j e => ?_, fun l => ?_⟩
  · refine Subtype.ext (h.sep _ _ ⟨?_⟩)
    refine .mk (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (j.2.trans i.2.symm))) fun g => ?_
    refine LinearMap.ext fun v => ?_
    change LinearEquiv.funCongrLeft ℂ ℂ (finCongr (j.2.trans i.2.symm)) (τ i.1 g v) =
      τ j.1 g (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (j.2.trans i.2.symm)) v)
    rw [hL i, hL j, map_smul, e]
  · have irr : IsIrreducible (oneRep l) :=
      Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.irreducible_of_line (finrank_fin_fun ℂ) _
    obtain ⟨j, ⟨e⟩⟩ := h.all 1 _ irr
    have dj : d j = 1 := by
      have := e.toLinearEquiv.finrank_eq
      rwa [finrank_fin_fun, finrank_fin_fun, eq_comm] at this
    refine ⟨⟨j, dj⟩, MonoidHom.ext fun g => ?_⟩
    let v : Fin 1 → ℂ := fun _ => 1
    have hv : v ≠ 0 := fun hv => one_ne_zero (congrFun hv 0)
    have ev : e.toLinearEquiv v ≠ 0 := fun h0 => hv (e.toLinearEquiv.map_eq_zero_iff.mp h0)
    have t : e.toLinearEquiv (oneRep l g v) = τ j g (e.toLinearEquiv v) :=
      IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
    rw [oneRep_apply, map_smul, hL ⟨j, dj⟩] at t
    exact (cancel ev t).symm

/-- Counting the degrees when all of them are `1`, `2` or `3`. -/
lemma degrees {r n : ℕ} {d : Fin r → ℕ} (h : ∀ j, d j = 1 ∨ d j = 2 ∨ d j = 3)
    (hs : ∑ j, d j ^ 2 = n) :
    univ.val.map d = Multiset.replicate (Nat.card {j // d j = 1}) 1 +
      Multiset.replicate (Nat.card {j // d j = 2}) 2 + Multiset.replicate (Nat.card {j // d j = 3}) 3 ∧
    Nat.card {j // d j = 1} + 4 * Nat.card {j // d j = 2} + 9 * Nat.card {j // d j = 3} = n := by
  have count (k : ℕ) : Multiset.count k (univ.val.map d) = Nat.card {j // d j = k} := by
    rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_def,
      Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun _ _ => eq_comm
  have e : univ.val.map d = Multiset.replicate (Nat.card {j // d j = 1}) 1 +
      Multiset.replicate (Nat.card {j // d j = 2}) 2 + Multiset.replicate (Nat.card {j // d j = 3}) 3 := by
    refine Multiset.ext.mpr fun k => ?_
    rw [count, Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_replicate, Multiset.count_replicate]
    by_cases h1 : k = 1
    · subst h1; simp
    by_cases h2 : k = 2
    · subst h2; simp
    by_cases h3 : k = 3
    · subst h3; simp
    have : IsEmpty {j // d j = k} := ⟨fun ⟨j, hj⟩ => by rcases h j with a | a | a <;> omega⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3]
  refine ⟨e, ?_⟩
  have s : ((univ.val.map d).map (· ^ 2)).sum = n := by rw [Multiset.map_map]; exact hs
  rw [e] at s
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    smul_eq_mul] at s
  omega

lemma of_multiset {r : ℕ} {d : Fin r → ℕ} {m : Multiset ℕ} (h : univ.val.map d = m) :
    ∑ j, d j ^ 2 = (m.map (· ^ 2)).sum ∧ Nat.card {j // d j = 1} = m.count 1 := by
  subst h
  refine ⟨by rw [Multiset.map_map]; rfl, ?_⟩
  rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_def,
    Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-! ### Dihedral groups -/

section dihedral
variable {n : ℕ} [NeZero n]

lemma pow_val_add {M : Type*} [Monoid M] {a : M} (ha : a ^ n = 1) (i j : ZMod n) :
    a ^ (i + j).val = a ^ i.val * a ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) n, pow_add, pow_mul, ha, one_pow, mul_one]

lemma pow_val_sub {M : Type*} [CommGroup M] {a : M} (ha : a ^ n = 1) (i j : ZMod n) :
    a ^ (i - j).val = a ^ i.val * (a ^ j.val)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← pow_val_add ha, sub_add_cancel]

lemma r_eq_pow (i : ZMod n) : (DihedralGroup.r i : DihedralGroup n) = DihedralGroup.r 1 ^ i.val := by
  rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]

/-- The homomorphism with `r ↦ a` and `s ↦ b`. -/
def signHom (a b : ℂˣ) (ha : a ^ 2 = 1) (han : a ^ n = 1) (hb : b ^ 2 = 1) :
    DihedralGroup n →* ℂˣ :=
  MonoidHom.mk' (fun g => match g with
    | .r i => a ^ i.val
    | .sr i => b * a ^ i.val) fun g h => by
    have inv (k : ℕ) : (a ^ k)⁻¹ = a ^ k :=
      inv_eq_of_mul_eq_one_left (by rw [← pow_add, ← two_mul, pow_mul, ha, one_pow])
    have bb : b * b = 1 := by rw [← sq, hb]
    rcases g with i | i <;> rcases h with j | j
    · simp only [DihedralGroup.r_mul_r]; exact pow_val_add han i j
    · simp only [DihedralGroup.r_mul_sr]
      rw [pow_val_sub han, inv, mul_comm (a ^ j.val), mul_left_comm]
    · simp only [DihedralGroup.sr_mul_r]
      rw [pow_val_add han, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr]
      rw [pow_val_sub han, inv, mul_mul_mul_comm, bb, one_mul, mul_comm]

lemma sq_eq_one_units (a : ℂˣ) : a ^ 2 = 1 ↔ a = 1 ∨ a = -1 := by
  rw [Units.ext_iff, Units.ext_iff, Units.ext_iff]
  simp [sq_eq_one_iff]

lemma dihedral_hom_data (hn : 1 < n) (f : DihedralGroup n →* ℂˣ) :
    f (.r 1) ^ 2 = 1 ∧ f (.r 1) ^ n = 1 ∧ f (.sr 0) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have e : (DihedralGroup.sr 0 : DihedralGroup n) * .r 1 * .sr 0 = (.r 1)⁻¹ := by
      rw [DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.inv_r]
      simp
    have s : f (.sr 0) * f (.sr 0) = 1 := by
      rw [← map_mul, DihedralGroup.sr_mul_self, map_one]
    have := congrArg f e
    rw [map_mul, map_mul, map_inv, mul_comm (f (.sr 0)), mul_assoc, s, mul_one] at this
    rw [sq]; nth_rewrite 1 [this]; exact inv_mul_cancel _
  · rw [← map_pow, DihedralGroup.r_one_pow_n, map_one]
  · rw [← map_pow, sq, DihedralGroup.sr_mul_self, map_one]

lemma card_dihedral_homs (hn : 1 < n) :
    Nat.card (DihedralGroup n →* ℂˣ) = if Even n then 4 else 2 := by
  let F : (DihedralGroup n →* ℂˣ) →
      {a : ℂˣ // a ^ 2 = 1 ∧ a ^ n = 1} × {b : ℂˣ // b ^ 2 = 1} := fun f =>
    (⟨f (.r 1), (dihedral_hom_data hn f).1, (dihedral_hom_data hn f).2.1⟩,
      ⟨f (.sr 0), (dihedral_hom_data hn f).2.2⟩)
  have : Fact (1 < n) := ⟨hn⟩
  have bij : Function.Bijective F := by
    constructor
    · intro f g e
      have h1 : f (.r 1) = g (.r 1) := congrArg (fun p => p.1.1) e
      have h2 : f (.sr 0) = g (.sr 0) := congrArg (fun p => p.2.1) e
      have hr (i : ZMod n) : f (.r i) = g (.r i) := by rw [r_eq_pow, map_pow, map_pow, h1]
      refine MonoidHom.ext fun x => ?_
      rcases x with i | i
      · exact hr i
      · have : (DihedralGroup.sr i : DihedralGroup n) = .sr 0 * .r i := by
          rw [DihedralGroup.sr_mul_r, zero_add]
        rw [this, map_mul, map_mul, h2, hr]
    · rintro ⟨⟨a, ha, han⟩, ⟨b, hb⟩⟩
      refine ⟨signHom a b ha han hb, ?_⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change a ^ (1 : ZMod n).val = a
        rw [ZMod.val_one, pow_one]
      · change b * a ^ (0 : ZMod n).val = b
        rw [ZMod.val_zero, pow_zero, mul_one]
  rw [Nat.card_congr (Equiv.ofBijective F bij), Nat.card_prod]
  have ne : (-1 : ℂˣ) ≠ 1 := by
    rw [Ne, Units.ext_iff]; norm_num
  have two : Nat.card {b : ℂˣ // b ^ 2 = 1} = 2 := by
    change Nat.card ({b : ℂˣ | b ^ 2 = 1}) = 2
    have : {b : ℂˣ | b ^ 2 = 1} = {1, -1} := by ext b; simp [sq_eq_one_units]
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair ne.symm]
  rw [two]
  rcases Nat.even_or_odd n with he | ho
  · have : Nat.card {a : ℂˣ // a ^ 2 = 1 ∧ a ^ n = 1} = 2 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun a : ℂˣ => a ^ 2 = 1) fun a => ?_), two]
      refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
      obtain ⟨k, hk⟩ := he
      rw [hk, ← two_mul, pow_mul, h, one_pow]
    rw [this, if_pos he]
  · have : Nat.card {a : ℂˣ // a ^ 2 = 1 ∧ a ^ n = 1} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y => ?_⟩, ⟨⟨1, by simp⟩⟩⟩
      have one (z : {a : ℂˣ // a ^ 2 = 1 ∧ a ^ n = 1}) : z.1 = 1 := by
        rcases (sq_eq_one_units _).mp z.2.1 with h | h
        · exact h
        · have := z.2.2
          rw [h, ho.neg_one_pow] at this
          exact absurd this ne
      exact Subtype.ext ((one x).trans (one y).symm)
    rw [this, if_neg (Nat.not_even_iff_odd.mpr ho)]

lemma dihedral_dim_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (DihedralGroup n) V) (h : IsIrreducible ρ) : finrank ℂ V ≤ 2 := by
  have := Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.nontrivial h
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ρ (.r 1))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have rv : ρ (.r 1) v = μ • v := hv.apply_eq_smul
  have back : ρ (.r (-1)) (ρ (.r 1) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, DihedralGroup.r_mul_r, neg_add_cancel,
      ← DihedralGroup.one_def, map_one, Module.End.one_apply]
  rw [rv, map_smul] at back
  have mne : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at back
    exact hv.2 back.symm
  have rm : ρ (.r (-1)) v = μ⁻¹ • v := by
    have := congrArg (fun w => μ⁻¹ • w) back
    simpa [inv_smul_smul₀ mne] using this
  set w := ρ (.sr 0) v with hw
  set W := Submodule.span ℂ (Set.range ![v, w]) with hW
  have vW : v ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have wW : w ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have rw1 : ρ (.r 1) w = μ⁻¹ • w := by
    have e : (DihedralGroup.r 1 : DihedralGroup n) * .sr 0 = .sr 0 * .r (-1) := by
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add]
    rw [hw, ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, rm, map_smul]
  have sw : ρ (.sr 0) w = v := by
    rw [hw, ← Module.End.mul_apply, ← map_mul, DihedralGroup.sr_mul_self, map_one, Module.End.one_apply]
  have stable (g : DihedralGroup n) (a : ρ g v ∈ W) (b : ρ g w ∈ W) : ∀ x ∈ W, ρ g x ∈ W := by
    intro x hx
    have : W ≤ W.comap (ρ g) := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact a
      · exact b
    exact this hx
  have sr1 : ∀ x ∈ W, ρ (.r 1) x ∈ W := stable _ (rv ▸ W.smul_mem _ vW) (rw1 ▸ W.smul_mem _ wW)
  have ss : ∀ x ∈ W, ρ (.sr 0) x ∈ W := stable _ (hw ▸ wW) (sw ▸ vW)
  have sr (i : ZMod n) : ∀ x ∈ W, ρ (.r i) x ∈ W := by
    rw [r_eq_pow, map_pow]
    generalize i.val = k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (sr1 x hx)
  have top : W = ⊤ := by
    refine Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.eq_top h W (fun g x hx => ?_) ?_
    · rcases g with i | i
      · exact sr i x hx
      · have : (DihedralGroup.sr i : DihedralGroup n) = .sr 0 * .r i := by
          rw [DihedralGroup.sr_mul_r, zero_add]
        rw [this, map_mul, Module.End.mul_apply]
        exact ss _ (sr i x hx)
    · intro e
      rw [e, Submodule.mem_bot] at vW
      exact hv.2 vW
  rw [← finrank_top, ← top, hW]
  exact (finrank_range_le_card ![v, w]).trans (by simp)

/-- The degrees of the irreducible characters of `D_n`. -/
lemma dihedral_degrees (hn : 1 < n) {r : ℕ} {d : Fin r → ℕ}
    {τ : ∀ j, Representation ℂ (DihedralGroup n) (Fin (d j) → ℂ)} (h : Complete d τ) :
    ∃ m, 4 * m + (if Even n then 4 else 2) = 2 * n ∧ Nat.card {j // d j = 2} = m ∧
      (∀ j, d j = 1 ∨ d j = 2) ∧
      univ.val.map d = Multiset.replicate (if Even n then 4 else 2) 1 + Multiset.replicate m 2 := by
  have le (j) : d j = 1 ∨ d j = 2 := by
    have a := dihedral_dim_le (τ j) (h.irr j)
    rw [finrank_fin_fun] at a
    have b := deg_pos h j
    omega
  have one : Nat.card {j // d j = 1} = if Even n then 4 else 2 := by
    rw [ones h, ← card_homs, card_dihedral_homs hn]
  have three : Nat.card {j // d j = 3} = 0 := by
    have : IsEmpty {j // d j = 3} := ⟨fun ⟨j, hj⟩ => by rcases le j with a | a <;> omega⟩
    exact Nat.card_of_isEmpty
  obtain ⟨e, s⟩ := degrees (fun j => (le j).imp_right Or.inl) (sum_sq h)
  rw [DihedralGroup.card, one, three] at s
  rw [one, three, Multiset.replicate_zero, add_zero] at e
  exact ⟨_, by omega, rfl, le, e⟩

/-- The plane representation with `r ↦ diag(z, z⁻¹)` and `s` the exchange of the coordinates. -/
def planeRep (z : ℂˣ) (hz : z ^ n = 1) : Representation ℂ (DihedralGroup n) (Fin 2 → ℂ) :=
  have hw : z⁻¹ ^ n = 1 := by rw [inv_pow, hz, inv_one]
  let M : DihedralGroup n → Matrix (Fin 2) (Fin 2) ℂ := fun g => match g with
    | .r i => !![((z ^ i.val : ℂˣ) : ℂ), 0; 0, ((z⁻¹ ^ i.val : ℂˣ) : ℂ)]
    | .sr i => !![0, ((z⁻¹ ^ i.val : ℂˣ) : ℂ); ((z ^ i.val : ℂˣ) : ℂ), 0]
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.toRingHom.toMonoidHom.comp
    { toFun := M
      map_one' := by
        change M (.r 0) = 1
        simp only [M, ZMod.val_zero, pow_zero, Units.val_one, Matrix.one_fin_two]
      map_mul' := fun g h => by
        have zz (i j : ZMod n) : ((z ^ (i - j).val : ℂˣ) : ℂ) =
            ((z ^ i.val : ℂˣ) : ℂ) * ((z⁻¹ ^ j.val : ℂˣ) : ℂ) := by
          rw [← Units.val_mul, pow_val_sub hz, inv_pow]
        have ww (i j : ZMod n) : ((z⁻¹ ^ (i - j).val : ℂˣ) : ℂ) =
            ((z⁻¹ ^ i.val : ℂˣ) : ℂ) * ((z ^ j.val : ℂˣ) : ℂ) := by
          rw [← Units.val_mul, pow_val_sub hw, inv_pow z j.val, inv_inv]
        have za (i j : ZMod n) : ((z ^ (i + j).val : ℂˣ) : ℂ) =
            ((z ^ i.val : ℂˣ) : ℂ) * ((z ^ j.val : ℂˣ) : ℂ) := by
          rw [← Units.val_mul, pow_val_add hz]
        have wa (i j : ZMod n) : ((z⁻¹ ^ (i + j).val : ℂˣ) : ℂ) =
            ((z⁻¹ ^ i.val : ℂˣ) : ℂ) * ((z⁻¹ ^ j.val : ℂˣ) : ℂ) := by
          rw [← Units.val_mul, pow_val_add hw]
        rcases g with i | i <;> rcases h with j | j <;>
          simp only [M, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr, Matrix.mul_fin_two, mul_zero, zero_mul, add_zero, zero_add,
            za, wa, zz, ww] <;>
          simp only [mul_comm] }

lemma planeRep_apply (z : ℂˣ) (hz : z ^ n = 1) (i : ZMod n) (v : Fin 2 → ℂ) :
    planeRep z hz (.r i) v = ![((z ^ i.val : ℂˣ) : ℂ) * v 0, ((z⁻¹ ^ i.val : ℂˣ) : ℂ) * v 1] ∧
    planeRep z hz (.sr i) v = ![((z⁻¹ ^ i.val : ℂˣ) : ℂ) * v 1, ((z ^ i.val : ℂˣ) : ℂ) * v 0] := by
  constructor <;>
  · funext a
    fin_cases a <;>
      simp [planeRep, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma planeRep_char (z : ℂˣ) (hz : z ^ n = 1) (i : ZMod n) :
    (planeRep z hz).character (.r i) = ((z ^ i.val : ℂˣ) : ℂ) + ((z⁻¹ ^ i.val : ℂˣ) : ℂ) ∧
    (planeRep z hz).character (.sr i) = 0 := by
  constructor <;>
  · rw [character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace,
      Fin.sum_univ_two]
    simp [LinearMap.toMatrix_apply, planeRep_apply]

lemma planeRep_irr (z : ℂˣ) (hz : z ^ n = 1) (hn : 1 < n) (hne : (z : ℂ) ≠ (z⁻¹ : ℂˣ)) :
    IsIrreducible (planeRep z hz) := by
  have : Fact (1 < n) := ⟨hn⟩
  refine { toNontrivial := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · exact bot_ne_top (α := Submodule ℂ (Fin 2 → ℂ)) (congrArg Subrepresentation.toSubmodule e)
  by_cases hW : W.toSubmodule = ⊥
  · exact .inl (Subrepresentation.toSubmodule_injective hW)
  refine .inr (Subrepresentation.toSubmodule_injective ?_)
  change W.toSubmodule = ⊤
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).mp hW
  have sne : (z : ℂ) - (z⁻¹ : ℂˣ) ≠ 0 := sub_ne_zero.mpr hne
  have e0 : (![1, 0] : Fin 2 → ℂ) ∈ W.toSubmodule ∨ (![0, 1] : Fin 2 → ℂ) ∈ W.toSubmodule := by
    have h1 := W.apply_mem_toSubmodule (.r 1) hv
    rw [(planeRep_apply z hz 1 v).1, ZMod.val_one, pow_one, pow_one] at h1
    by_cases c : v 0 = 0
    · have c1 : v 1 ≠ 0 := fun c1 => v0 (funext fun a => by fin_cases a <;> assumption)
      refine .inr ?_
      have : (![0, 1] : Fin 2 → ℂ) = (v 1)⁻¹ • v := by
        funext a; fin_cases a <;> simp [c, c1]
      rw [this]; exact W.toSubmodule.smul_mem _ hv
    · refine .inl ?_
      have h2 := W.toSubmodule.sub_mem h1 (W.toSubmodule.smul_mem ((z⁻¹ : ℂˣ) : ℂ) hv)
      have : (![1, 0] : Fin 2 → ℂ) = (((z : ℂ) - (z⁻¹ : ℂˣ)) * v 0)⁻¹ •
          (![(z : ℂ) * v 0, ((z⁻¹ : ℂˣ) : ℂ) * v 1] - ((z⁻¹ : ℂˣ) : ℂ) • v) := by
        funext a
        fin_cases a
        · change (1 : ℂ) = (((z : ℂ) - (z⁻¹ : ℂˣ)) * v 0)⁻¹ *
            ((z : ℂ) * v 0 - ((z⁻¹ : ℂˣ) : ℂ) * v 0)
          rw [← sub_mul, inv_mul_cancel₀ (mul_ne_zero sne c)]
        · change (0 : ℂ) = (((z : ℂ) - (z⁻¹ : ℂˣ)) * v 0)⁻¹ *
            (((z⁻¹ : ℂˣ) : ℂ) * v 1 - ((z⁻¹ : ℂˣ) : ℂ) * v 1)
          rw [sub_self, mul_zero]
      rw [this]; exact W.toSubmodule.smul_mem _ h2
  have both : (![1, 0] : Fin 2 → ℂ) ∈ W.toSubmodule ∧ (![0, 1] : Fin 2 → ℂ) ∈ W.toSubmodule := by
    rcases e0 with h | h
    · have s := W.apply_mem_toSubmodule (.sr 0) h
      rw [(planeRep_apply z hz 0 _).2] at s
      exact ⟨h, by simpa using s⟩
    · have s := W.apply_mem_toSubmodule (.sr 0) h
      rw [(planeRep_apply z hz 0 _).2] at s
      exact ⟨by simpa using s, h⟩
  rw [Submodule.eq_top_iff']
  intro x
  have : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
    funext a; fin_cases a <;> simp
  rw [this]
  exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ both.1) (W.toSubmodule.smul_mem _ both.2)

end dihedral

/-! ### Exercise 11 -/

/-- `x.grp.extensions.characters.11.solution`, part (a). -/
theorem sylow_centre_class (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (_ha : 1 ≤ a)
    {G : Type u} [Group G] [Finite G] (hG : Nat.card G = p ^ a * q ^ b)
    (P : Sylow p G) (z : G) (hz : z ∈ (P : Subgroup G)) (hc : ∀ x ∈ (P : Subgroup G), x * z = z * x) :
    (P : Subgroup G) ≤ Subgroup.centralizer {z} ∧
    (Subgroup.centralizer {z}).index ∣ (P : Subgroup G).index ∧
    (P : Subgroup G).index = q ^ b ∧
    Nat.card {x : G // IsConj z x} = (Subgroup.centralizer {z}).index ∧
    ∃ k, Nat.card {x : G // IsConj z x} = q ^ k := by
  have _ := hz
  have le : (P : Subgroup G) ≤ Subgroup.centralizer {z} := fun x hx => by
    rw [Subgroup.mem_centralizer_singleton_iff]; exact hc x hx
  have dvd := Subgroup.index_dvd_of_le le
  have : Fact p.Prime := ⟨hp⟩
  have cardP : Nat.card (P : Subgroup G) = p ^ a := by
    rw [P.card_eq_multiplicity, hG]
    congr 1
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hq]
    simp [hpq.symm]
  have idx : (P : Subgroup G).index = q ^ b := by
    have := (P : Subgroup G).card_mul_index
    rw [cardP, hG] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) this
  have cls : Nat.card {x : G // IsConj z x} = (Subgroup.centralizer {z}).index := by
    have e : {x : G | IsConj z x} = MulAction.orbit (ConjAct G) z := by
      ext x
      rw [ConjAct.mem_orbit_conjAct]
      exact isConj_comm
    change Nat.card ({x : G | IsConj z x}) = _
    rw [e, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) z),
      ← Subgroup.index, ConjAct.stabilizer_eq_centralizer]
    rfl
  refine ⟨le, dvd, idx, cls, ?_⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).mp (idx ▸ dvd)
  exact ⟨k, cls.trans hk⟩

/-- The Sylow subgroup of `S₄` used in part (b), as a list of permutations of `0, 1, 2, 3`. -/
def P4 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure {finRotate 4, Equiv.swap 0 2}

def list4 : Finset (Equiv.Perm (Fin 4)) :=
  {1, finRotate 4, finRotate 4 * finRotate 4, finRotate 4 * finRotate 4 * finRotate 4,
    Equiv.swap 0 2, finRotate 4 * Equiv.swap 0 2, finRotate 4 * finRotate 4 * Equiv.swap 0 2,
    finRotate 4 * finRotate 4 * finRotate 4 * Equiv.swap 0 2}

lemma mem_P4 (x : Equiv.Perm (Fin 4)) : x ∈ P4 ↔ x ∈ list4 := by
  constructor
  · intro hx
    have closed : ∀ a ∈ list4, ∀ b ∈ list4, a * b ∈ list4 := by decide
    have inv : ∀ a ∈ list4, a⁻¹ ∈ list4 := by decide
    let H : Subgroup (Equiv.Perm (Fin 4)) :=
      { carrier := {x | x ∈ list4}
        mul_mem' := fun ha hb => closed _ ha _ hb
        one_mem' := by change (1 : Equiv.Perm (Fin 4)) ∈ list4; decide
        inv_mem' := fun ha => inv _ ha }
    have : P4 ≤ H := by
      rw [P4, Subgroup.closure_le]
      intro y hy
      rcases hy with rfl | hy
      · change finRotate 4 ∈ list4; decide
      · rw [Set.mem_singleton_iff] at hy
        subst hy; change Equiv.swap 0 2 ∈ list4; decide
    exact this hx
  · intro hx
    have r : finRotate 4 ∈ P4 := Subgroup.subset_closure (.inl rfl)
    have s : Equiv.swap (0 : Fin 4) 2 ∈ P4 := Subgroup.subset_closure (.inr rfl)
    simp only [list4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact one_mem _
      | exact r
      | exact s
      | exact mul_mem r r
      | exact mul_mem (mul_mem r r) r
      | exact mul_mem r s
      | exact mul_mem (mul_mem r r) s
      | exact mul_mem (mul_mem (mul_mem r r) r) s

/-- `x.grp.extensions.characters.11.solution`, part (b). The points `1, 2, 3, 4` are `0, 1, 2, 3`. -/
theorem sylow_noncentral_example :
    Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 ∧ Nat.card P4 = 2 ^ 3 ∧
    Equiv.swap 0 2 ∈ P4 ∧
    Nat.card {x : Equiv.Perm (Fin 4) // IsConj (Equiv.swap 0 2) x} = 6 ∧
    (∀ x : Equiv.Perm (Fin 4), IsConj (Equiv.swap 0 2) x ↔ x.IsSwap) ∧
    (¬ ∃ k, (6 : ℕ) = 3 ^ k) ∧
    Equiv.swap 0 2 * finRotate 4 ≠ finRotate 4 * Equiv.swap (0 : Fin 4) 2 ∧
    (∀ x, (x ∈ P4 ∧ ∀ y ∈ P4, y * x = x * y) ↔ x = 1 ∨ x = Equiv.swap 0 2 * Equiv.swap 1 3) ∧
    Nat.card {x : Equiv.Perm (Fin 4) // IsConj (Equiv.swap 0 2 * Equiv.swap 1 3) x} = 3 := by
  have hconj (z x : Equiv.Perm (Fin 4)) : IsConj z x ↔ ∃ c, c * z * c⁻¹ = x := isConj_iff
  refine ⟨?_, ?_, (mem_P4 _).mpr (by decide), ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (Equiv.subtypeEquivRight mem_P4), Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  · simp_rw [hconj]
    rw [Nat.card_eq_fintype_card]; decide
  · simp_rw [hconj, Equiv.Perm.IsSwap]
    decide
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp at hk
    · simp at hk
    · have : 9 ≤ 3 ^ (k + 1 + 1) := by
        rw [pow_succ, pow_succ]
        have := Nat.one_le_pow k 3 (by norm_num)
        omega
      omega
  · intro x
    simp_rw [mem_P4]
    revert x
    decide
  · simp_rw [hconj]
    rw [Nat.card_eq_fintype_card]; decide

/-! ### Exercise 12 -/

/-- `x.grp.extensions.characters.12.solution`: the lines B, E, F, A, D, and the failure of the
conclusions of lines C and G. -/
theorem averaging_lines :
    (∀ (G : Type u) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
      let P : V →ₗ[ℂ] V := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g
      (∀ h, ρ h * P = P) ∧
      ((∀ v, P v ∈ ρ.invariants) ∧ (∀ v ∈ ρ.invariants, P v = v) ∧
        LinearMap.range P = ρ.invariants ∧ ∀ v, P (P v) = P v) ∧
      IsCompl ρ.invariants (LinearMap.ker P) ∧
      LinearMap.trace ℂ V P = finrank ℂ ρ.invariants ∧
      (finrank ℂ ρ.invariants : ℂ) = (Fintype.card G : ℂ)⁻¹ * ∑ g, ρ.character g ∧
      (IsIrreducible ρ → ((∀ g, ρ g = 1) → P = LinearMap.id) ∧ ((¬ ∀ g, ρ g = 1) → P = 0))) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : Representation ℂ G (Fin 2 → ℂ)),
      ¬ ∃ c : ℂ, (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g = c • LinearMap.id) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
     let B : Matrix (Fin 2) (Fin 2) ℂ := !![-1, 0; 0, 0]
     let HasEigenbasis (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
       ∃ b : Basis (Fin 2) ℂ (Fin 2 → ℂ), ∀ i, ∃ c : ℂ, M.mulVec (b i) = c • b i
     HasEigenbasis A ∧ HasEigenbasis B ∧ A + B = !![0, 1; 0, 0] ∧ ¬ HasEigenbasis (A + B)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ V _ _ _ ρ P
    have ne : (Fintype.card G : ℂ) ≠ 0 := Shared.card_ne G
    have hB (h : G) : ρ h * P = P := by
      simp only [P, mul_smul_comm, mul_sum, ← map_mul]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g)
    have inv (v : V) : P v ∈ ρ.invariants := fun h => by
      rw [← Module.End.mul_apply, hB]
    have fix (v : V) (hv : v ∈ ρ.invariants) : P v = v := by
      simp only [P, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply]
      rw [sum_congr rfl fun g _ => hv g, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ ne]
    have range : LinearMap.range P = ρ.invariants := by
      refine le_antisymm ?_ fun v hv => ⟨v, fix v hv⟩
      rintro _ ⟨v, rfl⟩; exact inv v
    have idem (v : V) : P (P v) = P v := fix _ (inv v)
    have compl : IsCompl ρ.invariants (LinearMap.ker P) := by
      constructor
      · rw [Submodule.disjoint_def]
        intro v hv hk
        rw [← fix v hv]; exact hk
      · rw [codisjoint_iff, Submodule.eq_top_iff']
        intro v
        refine Submodule.mem_sup.mpr ⟨P v, inv v, v - P v, ?_, by abel⟩
        rw [LinearMap.mem_ker, map_sub, idem, sub_self]
    have trP : LinearMap.trace ℂ V P = finrank ℂ ρ.invariants := by
      have : LinearMap.IsProj ρ.invariants P := ⟨inv, fix⟩
      exact this.trace
    refine ⟨hB, ⟨inv, fix, range, idem⟩, compl, trP, ?_, fun irr => ⟨fun t => ?_, fun nt => ?_⟩⟩
    · rw [← trP]
      simp only [P, map_smul, map_sum, smul_eq_mul]
      rfl
    · refine LinearMap.ext fun v => fix v fun g => ?_
      rw [t g, Module.End.one_apply]
    · have bot : ρ.invariants = ⊥ := by
        by_contra ne'
        have top := Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.eq_top irr ρ.invariants
          (fun g w hw => by rw [hw g]; exact hw) ne'
        refine nt fun g => LinearMap.ext fun v => ?_
        have : v ∈ ρ.invariants := by rw [top]; trivial
        exact this g
      refine LinearMap.ext fun v => ?_
      have := inv v
      rwa [bot, Submodule.mem_bot] at this
  · refine ⟨Equiv.Perm (Fin 2), inferInstance, inferInstance,
      perm ℂ (Equiv.Perm (Fin 2)) (Fin 2), ?_⟩
    rintro ⟨c, hc⟩
    have e := congrFun (LinearMap.congr_fun hc (Pi.single 0 1)) 1
    have u : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    simp [u, sum_pair ne, Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.perm_apply] at e
  · intro A B HasEigenbasis
    have mk (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) (a b : ℂ)
        (li : LinearIndependent ℂ ![u, v]) (hu : M.mulVec u = a • u) (hv : M.mulVec v = b • v) :
        HasEigenbasis M := by
      refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp), fun i => ?_⟩
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
      fin_cases i
      · exact ⟨a, hu⟩
      · exact ⟨b, hv⟩
    have li (u v : Fin 2 → ℂ) (h : u 0 * v 1 - u 1 * v 0 ≠ 0) : LinearIndependent ℂ ![u, v] := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      have e0 := congrFun e 0
      have e1 := congrFun e 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
      constructor
      · have : s * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * e0 - v 0 * e1
        exact (mul_eq_zero.mp this).resolve_right h
      · have : t * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * e1 - u 1 * e0
        exact (mul_eq_zero.mp this).resolve_right h
    have sum : A + B = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
    refine ⟨mk A ![1, 0] ![1, -1] 1 0 (li _ _ (by norm_num)) ?_ ?_,
      mk B ![1, 0] ![0, 1] (-1) 0 (li _ _ (by norm_num)) ?_ ?_, sum, ?_⟩
    · funext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    · funext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    · funext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]
    · funext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]
    · rintro ⟨b, hb⟩
      rw [sum] at hb
      have second (i : Fin 2) : b i 1 = 0 := by
        obtain ⟨c, hc⟩ := hb i
        have e0 := congrFun hc 0
        have e1 := congrFun hc 1
        simp [Matrix.mulVec, dotProduct] at e0 e1
        rcases e1 with e1 | e1
        · rw [e0, e1, zero_mul]
        · exact e1
      have : (![0, 1] : Fin 2 → ℂ) 1 = 0 := by
        rw [← b.sum_repr ![0, 1], Finset.sum_apply]
        exact sum_eq_zero fun i _ => by rw [Pi.smul_apply, second, smul_zero]
      exact one_ne_zero this

/-! ### Exercise 13 -/

/-- `l` is the multiset of the dimensions in some complete list: the degrees of the irreducible
characters of `G`. -/
def HasDegrees (G : Type u) [Group G] (l : Multiset ℕ) : Prop :=
  ∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
    Complete d τ ∧ univ.val.map d = l

/-- `x.grp.extensions.characters.13.solution`: the lists (a) to (e). -/
theorem degree_lists :
    HasDegrees (DihedralGroup 5) {1, 1, 2, 2} ∧
    (∀ (G : Type u) [Group G] [Finite G], ¬ HasDegrees G {1, 1, 1, 2}) ∧
    HasDegrees (alternatingGroup (Fin 4)) {1, 1, 1, 3} ∧
    (∀ (G : Type u) [Group G] [Finite G], ¬ HasDegrees G {1, 1, 1, 1, 1, 1, 2}) ∧
    (∀ (G : Type u) [Group G] [Finite G], ¬ HasDegrees G {1, 2, 3}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, d, τ, h⟩ := complete_exists (DihedralGroup 5)
    obtain ⟨m, hm, -, -, e⟩ := dihedral_degrees (by norm_num) h
    have ne : ¬ Even 5 := by decide
    simp only [if_neg ne] at hm e
    obtain rfl : m = 2 := by omega
    exact ⟨r, d, τ, h, e⟩
  · rintro G _ _ ⟨r, d, τ, h, e⟩
    have := Fintype.ofFinite G
    have s := sum_sq h
    have o := ones h
    rw [(of_multiset e).1] at s
    rw [(of_multiset e).2] at o
    have card : Nat.card G = 7 := by
      rw [Nat.card_eq_fintype_card, ← s]; decide
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have cyc : IsCyclic G := isCyclic_of_prime_card card
    have bot : commutator G = ⊥ := by
      rw [commutator_eq_bot_iff_center_eq_top, eq_top_iff]
      intro x _
      rw [Subgroup.mem_center_iff]
      intro y
      let := IsCyclic.commGroup (α := G)
      exact mul_comm y x
    rw [bot, Subgroup.index_bot, card] at o
    exact absurd o (by decide)
  · have c4 : Nat.card (Fin 4) = 4 := by simp
    have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    have idx : (commutator (alternatingGroup (Fin 4))).index = 3 := by
      rw [← alternatingGroup.kleinFour_eq_commutator c4]
      have := (alternatingGroup.kleinFour (Fin 4)).card_mul_index
      rw [alternatingGroup.kleinFour_card_of_card_eq_four c4, cA] at this
      omega
    obtain ⟨r, d, τ, h⟩ := complete_exists (alternatingGroup (Fin 4))
    have s := sum_sq h
    rw [← Nat.card_eq_fintype_card, cA] at s
    have le (j) : d j = 1 ∨ d j = 2 ∨ d j = 3 := by
      have a := single_le_sum (f := fun j => d j ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [s] at a
      have b := deg_pos h j
      have c : d j < 4 := by
        by_contra c
        have := Nat.pow_le_pow_left (show 4 ≤ d j by omega) 2
        omega
      omega
    obtain ⟨e, t⟩ := degrees le s
    rw [ones h, idx] at e t
    have c3 : Nat.card {j // d j = 3} = 1 := by omega
    have c2 : Nat.card {j // d j = 2} = 0 := by omega
    rw [c2, c3] at e
    exact ⟨r, d, τ, h, e⟩
  · rintro G _ _ ⟨r, d, τ, h, e⟩
    have := Fintype.ofFinite G
    have s := sum_sq h
    have o := ones h
    rw [(of_multiset e).1] at s
    rw [(of_multiset e).2] at o
    have card : Nat.card G = 10 := by
      rw [Nat.card_eq_fintype_card, ← s]; decide
    have dvd := (commutator G).index_dvd_card
    rw [← o, card] at dvd
    exact absurd dvd (by decide)
  · rintro G _ _ ⟨r, d, τ, h, e⟩
    have := Fintype.ofFinite G
    have s := sum_sq h
    have o := ones h
    rw [(of_multiset e).1] at s
    rw [(of_multiset e).2] at o
    have card : Nat.card G = 14 := by
      rw [Nat.card_eq_fintype_card, ← s]; decide
    have top : commutator G = ⊤ := by
      rw [← Subgroup.index_eq_one, ← o]; decide
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [card]; norm_num)
    have idx : (Subgroup.zpowers x).index = 2 := by
      have := (Subgroup.zpowers x).card_mul_index
      rw [Nat.card_zpowers, hx, card] at this
      omega
    have : (Subgroup.zpowers x).Normal := Subgroup.normal_of_index_eq_two idx
    have le : commutator G ≤ Subgroup.zpowers x := by
      rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : IsCyclic (G ⧸ Subgroup.zpowers x) := isCyclic_of_prime_card (p := 2) idx
      let := IsCyclic.commGroup (α := G ⧸ Subgroup.zpowers x)
      exact ⟨⟨mul_comm⟩⟩
    rw [top, top_le_iff] at le
    rw [le, Subgroup.index_top] at idx
    exact absurd idx (by decide)

/-! ### Exercise 14 -/

lemma orthogonal_zero {G : Type u} [Group G] [Fintype G] (f : G → ℂ)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    (h0 : ∀ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ → ip σ.character f = 0) :
    f = 0 := by
  have ne : (Fintype.card G : ℂ) ≠ 0 := Shared.card_ne G
  have commute {V : Type u} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (h : G) :
      ρ h * (∑ g, conj (f g) • ρ g) = (∑ g, conj (f g) • ρ g) * ρ h := by
    rw [mul_sum, sum_mul]
    refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ fun g => ?_
    change ρ h * (conj (f g) • ρ g) = (conj (f (h * g * h⁻¹)) • ρ (h * g * h⁻¹)) * ρ h
    rw [hf, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have zeroIrr {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) (irr : IsIrreducible ρ) : (∑ g, conj (f g) • ρ g) = 0 := by
    let T : IntertwiningMap ρ ρ :=
      ⟨∑ g, conj (f g) • ρ g, fun h => (commute ρ h).symm⟩
    obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective T
    have hT : (∑ g, conj (f g) • ρ g) = c • LinearMap.id := by
      have := congrArg IntertwiningMap.toLinearMap hc
      exact this.symm
    have ipz : ip ρ.character f = 0 := by
      obtain ⟨a, ⟨e⟩⟩ := CharacterDetermines.coordinates ρ irr
      rw [CharacterProperties.iso e]
      exact h0 _ _ a.2.2
    have tr := congrArg (LinearMap.trace ℂ V) hT
    rw [map_sum, map_smul, LinearMap.trace_id] at tr
    have : ∑ g, conj (f g) * ρ.character g = 0 := by
      have e : ∑ g, conj (f g) * ρ.character g = ∑ g, ρ.character g * conj (f g) :=
        sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]
      exact (mul_eq_zero.mp ipz).resolve_left (inv_ne_zero ne)
    simp only [map_smul, smul_eq_mul] at tr
    rw [show ∑ g, conj (f g) * LinearMap.trace ℂ V (ρ g) = 0 from this] at tr
    have := Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.nontrivial irr
    have dim : (finrank ℂ V : ℂ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
    rw [hT, (mul_eq_zero.mp tr.symm).resolve_right dim, zero_smul]
  have zeroAll : (∑ g, conj (f g) • perm ℂ G G g) = 0 := by
    have neG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    obtain ⟨k, U, dec⟩ := CompleteReducibility.complete_reducibility neG (perm ℂ G G)
    have le (i) : (U i).toSubmodule ≤ LinearMap.ker (∑ g, conj (f g) • perm ℂ G G g) := by
      intro x hx
      have z := LinearMap.congr_fun (zeroIrr (U i).toRepresentation (dec.irreducible i)) ⟨x, hx⟩
      have z' := congrArg (U i).toSubmodule.subtype z
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        LinearMap.zero_apply, map_zero] at z'
      rw [LinearMap.mem_ker, LinearMap.coe_sum, Finset.sum_apply]
      exact z'
    have : LinearMap.ker (∑ g, conj (f g) • perm ℂ G G g) = ⊤ := by
      rw [eq_top_iff, ← dec.internal.submodule_iSup_eq_top]
      exact iSup_le le
    exact LinearMap.ker_eq_top.mp this
  classical
  funext x
  have e := congrFun (LinearMap.congr_fun zeroAll (Pi.single 1 1)) x
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.perm_single, smul_eq_mul, mul_one,
    Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply, Pi.single_apply, mul_ite,
    mul_zero, sum_ite_eq, mem_univ, if_true] at e
  simpa using e

/-- The space of class functions. -/
def classFunctions (G : Type u) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ g h, f (h * g * h⁻¹) = f g}
  add_mem' ha hb g h := by simp only [Pi.add_apply, ha g h, hb g h]
  zero_mem' _ _ := rfl
  smul_mem' c a ha g h := by simp only [Pi.smul_apply, ha g h]

lemma finrank_classFunctions (G : Type u) [Group G] [Finite G] :
    finrank ℂ (classFunctions G) = Nat.card (ConjClasses G) := by
  have := Fintype.ofFinite (ConjClasses G)
  let e : (ConjClasses G → ℂ) ≃ₗ[ℂ] classFunctions G :=
    { toFun := fun f => ⟨fun g => f (ConjClasses.mk g), fun g h => congrArg f
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h⁻¹, by group⟩))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => Quotient.lift a.1 fun x y h => by
        obtain ⟨c, hc⟩ := isConj_iff.mp h
        rw [← hc, a.2 x c]
      left_inv := fun f => funext fun C => Quotient.inductionOn C fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

lemma characters_basis {G : Type u} [Group G] [Fintype G] {r : ℕ} {d : Fin r → ℕ}
    {τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)} (h : Complete d τ) :
    (∀ j, (τ j).character ∈ classFunctions G) ∧
    LinearIndependent ℂ (fun j => (τ j).character) ∧
    Submodule.span ℂ (Set.range fun j => (τ j).character) = classFunctions G ∧
    r = Nat.card (ConjClasses G) := by
  have mem (j) : (τ j).character ∈ classFunctions G := CharacterProperties.class_function (τ j)
  have ind : LinearIndependent ℂ (fun j => (τ j).character) :=
    CharacterDetermines.independent τ h.irr h.sep
  have span : Submodule.span ℂ (Set.range fun j => (τ j).character) = classFunctions G := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun a ha => ?_
    · rintro _ ⟨j, rfl⟩; exact mem j
    let c : Fin r → ℂ := fun i => ip a (τ i).character
    let f : G → ℂ := a - ∑ i, c i • (τ i).character
    have fc : f ∈ classFunctions G :=
      (classFunctions G).sub_mem ha (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem i))
    have f0 (j : Fin r) : ip f (τ j).character = 0 := by
      have split : ip f (τ j).character = ip a (τ j).character -
          ip (fun g => ∑ i, c i * (τ i).character g) (τ j).character := by
        unfold Shared.ip
        rw [← mul_sub, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun g _ => ?_
        simp only [f, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
      rw [split, Shared.ip_smul_sum]
      have o (i : Fin r) : ip (τ i).character (τ j).character = if i = j then 1 else 0 := by
        rw [CharacterDetermines.orth _ _ (h.irr i) (h.irr j)]
        refine ite_congr (propext ⟨h.sep i j, ?_⟩) (fun _ => rfl) fun _ => rfl
        rintro rfl
        exact ⟨.refl _⟩
      simp [o, c]
    have zero : f = 0 := by
      refine orthogonal_zero f fc fun n σ irr => ?_
      obtain ⟨j, ⟨e⟩⟩ := h.all n σ irr
      rw [CharacterProperties.iso e, ← Shared.ip_conj, f0, map_zero]
    have : a = ∑ i, c i • (τ i).character := sub_eq_zero.mp zero
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨mem, ind, span, ?_⟩
  have := finrank_span_eq_card ind
  rw [span, finrank_classFunctions, Fintype.card_fin] at this
  exact this.symm

/-- `x.grp.extensions.characters.14.solution`: (a) a class function orthogonal to every irreducible
character is zero; (b) the irreducible characters are a basis of the class functions, and their number is
the number of conjugacy classes. -/
theorem class_functions (G : Type u) [Group G] [Fintype G] :
    (∀ f : G → ℂ, (∀ g h, f (h * g * h⁻¹) = f g) →
      (∀ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ → ip σ.character f = 0) →
      f = 0) ∧
    (∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)), Complete d τ) ∧
    ∀ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)), Complete d τ →
      (∀ j, (τ j).character ∈ classFunctions G) ∧
      LinearIndependent ℂ (fun j => (τ j).character) ∧
      Submodule.span ℂ (Set.range fun j => (τ j).character) = classFunctions G ∧
      r = Nat.card (ConjClasses G) :=
  ⟨orthogonal_zero, complete_exists G, fun _ _ _ h => characters_basis h⟩

/-! ### Exercise 15 -/

lemma card_conj {G : Type u} [Group G] (z : G) :
    Nat.card {x : G // IsConj z x} = (Subgroup.centralizer {z}).index := by
  have e : {x : G | IsConj z x} = MulAction.orbit (ConjAct G) z := by
    ext x
    rw [ConjAct.mem_orbit_conjAct]
    exact isConj_comm
  change Nat.card ({x : G | IsConj z x}) = _
  rw [e, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) z),
    ← Subgroup.index, ConjAct.stabilizer_eq_centralizer]
  rfl

/-- `x.grp.extensions.characters.15.solution`: the second orthogonality relation. -/
theorem column_orthogonality (G : Type u) [Group G] [Fintype G] (r : ℕ) (d : Fin r → ℕ)
    (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)) (h : Complete d τ) (g k : G) :
    (IsConj g k → ∑ i, (τ i).character g * conj ((τ i).character k)
      = Nat.card (Subgroup.centralizer {g})) ∧
    (¬ IsConj g k → ∑ i, (τ i).character g * conj ((τ i).character k) = 0) := by
  classical
  have := Fintype.ofFinite (ConjClasses G)
  have rr := (characters_basis h).2.2.2
  have e : Fin r ≃ ConjClasses G :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← rr])
  let rep : ConjClasses G → G := Quotient.out
  have hrep (C) : ConjClasses.mk (rep C) = C := Quotient.out_eq C
  let c : Fin r → ℝ := fun j => Nat.card (e j).carrier
  have cpos (j) : 0 < c j := by
    have : Nonempty (e j).carrier := ⟨⟨rep (e j), ConjClasses.mem_carrier_iff_mk_eq.mpr (hrep _)⟩⟩
    exact Nat.cast_pos.mpr (Nat.card_pos (α := (e j).carrier))
  have gpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have gne : (Fintype.card G : ℂ) ≠ 0 := Shared.card_ne G
  let s : Fin r → ℂ := fun j => (Real.sqrt (c j / Fintype.card G) : ℝ)
  have s2 (j) : s j * s j = (c j : ℂ) / Fintype.card G := by
    simp only [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (cpos j).le gpos.le)]
    push_cast; rfl
  have sconj (j) : conj (s j) = s j := Complex.conj_ofReal _
  let U : Matrix (Fin r) (Fin r) ℂ := .of fun i j => s j * (τ i).character (rep (e j))
  have rows : U * U.conjTranspose = 1 := by
    ext i l
    have o : ip (τ i).character (τ l).character = if i = l then 1 else 0 := by
      rw [CharacterDetermines.orth _ _ (h.irr i) (h.irr l)]
      refine ite_congr (propext ⟨h.sep i l, ?_⟩) (fun _ => rfl) fun _ => rfl
      rintro rfl
      exact ⟨.refl _⟩
    rw [Shared.ip_classes _ _ (CharacterProperties.class_function (τ i))
      (CharacterProperties.class_function (τ l)) rep hrep, ← e.sum_comp, mul_sum] at o
    rw [Matrix.mul_apply, Matrix.one_apply, ← o]
    refine sum_congr rfl fun j _ => ?_
    have : U i j * U.conjTranspose j l =
        (s j * s j) * ((τ i).character (rep (e j)) * conj ((τ l).character (rep (e j)))) := by
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, ← starRingEnd_apply, map_mul, sconj]
      ring
    rw [this, s2]
    simp only [c, Complex.ofReal_natCast]
    ring
  have cols : U.conjTranspose * U = 1 := mul_eq_one_comm.mp rows
  have entry (j m : Fin r) : (s j * s m) *
      (∑ i, (τ i).character (rep (e m)) * conj ((τ i).character (rep (e j)))) =
      if j = m then 1 else 0 := by
    have := congrFun (congrFun cols j) m
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, ← starRingEnd_apply, map_mul, sconj]
    ring
  set m := e.symm (ConjClasses.mk g) with hm
  set j := e.symm (ConjClasses.mk k) with hj
  have value (x : G) (n : Fin r) (hn : n = e.symm (ConjClasses.mk x)) (i : Fin r) :
      (τ i).character (rep (e n)) = (τ i).character x := by
    have : ConjClasses.mk (rep (e n)) = ConjClasses.mk x := by rw [hrep, hn, e.apply_symm_apply]
    obtain ⟨y, hy⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp this)
    rw [← hy]
    exact (CharacterProperties.class_function (τ i) _ _).symm
  have E := entry j m
  simp_rw [value g m hm, value k j hj] at E
  have iff : j = m ↔ IsConj g k := by
    rw [hm, hj, e.symm.injective.eq_iff, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
  constructor
  · intro hc
    have jm := iff.mpr hc
    rw [ite_eq_left jm, ← jm, s2] at E
    have size : Nat.card (e j).carrier = (Subgroup.centralizer {g}).index := by
      have : e j = ConjClasses.mk g := by rw [jm, hm, e.apply_symm_apply]
      rw [this, ← card_conj]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
    have mul := (Subgroup.centralizer {g}).card_mul_index
    rw [← size, Nat.card_eq_fintype_card (α := G)] at mul
    have cne : (c j : ℂ) ≠ 0 := by exact_mod_cast (cpos j).ne'
    have mul' : (Nat.card (Subgroup.centralizer {g}) : ℂ) * (c j : ℂ) = Fintype.card G := by
      simp only [c, Complex.ofReal_natCast]; exact_mod_cast mul
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq gne, ← mul', mul_comm (Nat.card _ : ℂ)] at E
    exact mul_left_cancel₀ cne E
  · intro hc
    rw [ite_eq_right (fun x => hc (iff.mp x))] at E
    have ne (n) : s n ≠ 0 := by
      intro z
      have := s2 n
      rw [z, mul_zero, eq_comm, div_eq_zero_iff] at this
      rcases this with t | t
      · exact (cpos n).ne' (by exact_mod_cast t)
      · exact gne t
    exact (mul_eq_zero.mp E).resolve_left (mul_ne_zero (ne j) (ne m))

/-! ### Exercise 16 -/

/-- `x.grp.extensions.characters.16.solution`, parts (a) and (b), with the linear characters. -/
theorem dihedral_character_degrees :
    (HasDegrees (DihedralGroup 3) {1, 1, 2} ∧ HasDegrees (DihedralGroup 4) {1, 1, 1, 1, 2} ∧
      HasDegrees (DihedralGroup 5) {1, 1, 2, 2} ∧ HasDegrees (DihedralGroup 6) {1, 1, 1, 1, 2, 2}) ∧
    ∀ (n : ℕ), 3 ≤ n →
      HasDegrees (DihedralGroup n) (Multiset.replicate (if Even n then 4 else 2) 1 +
        Multiset.replicate ((n - 1) / 2) 2) ∧
      Nat.card (DihedralGroup n →* ℂˣ) = (if Even n then 4 else 2) ∧
      (∀ f : DihedralGroup n →* ℂˣ, (f (.r 1) = 1 ∨ f (.r 1) = -1) ∧ (f (.sr 0) = 1 ∨ f (.sr 0) = -1) ∧
        (Odd n → f (.r 1) = 1)) ∧
      (∀ a b : ℂˣ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (Odd n → a = 1) →
        ∃ f : DihedralGroup n →* ℂˣ, f (.r 1) = a ∧ f (.sr 0) = b) := by
  have general (n : ℕ) (hn : 3 ≤ n) : HasDegrees (DihedralGroup n)
      (Multiset.replicate (if Even n then 4 else 2) 1 + Multiset.replicate ((n - 1) / 2) 2) := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨r, d, τ, h⟩ := complete_exists (DihedralGroup n)
    obtain ⟨m, hm, -, -, e⟩ := dihedral_degrees (by omega) h
    have : m = (n - 1) / 2 := by
      rcases Nat.even_or_odd n with p | p
      · rw [ite_eq_left p] at hm
        obtain ⟨t, ht⟩ := p
        omega
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr p)] at hm
        obtain ⟨t, ht⟩ := p
        omega
    exact ⟨r, d, τ, h, this ▸ e⟩
  refine ⟨⟨general 3 le_rfl, general 4 (by norm_num), general 5 (by norm_num),
    general 6 (by norm_num)⟩, fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  refine ⟨general n hn, card_dihedral_homs (by omega), fun f => ?_, fun a b ha hb odd => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := dihedral_hom_data (by omega) f
    refine ⟨(sq_eq_one_units _).mp h1, (sq_eq_one_units _).mp h3, fun p => ?_⟩
    rcases (sq_eq_one_units _).mp h1 with h | h
    · exact h
    · rw [h, p.neg_one_pow, Units.ext_iff] at h2
      norm_num at h2
  · have an : a ^ n = 1 := by
      rcases Nat.even_or_odd n with p | p
      · obtain ⟨t, ht⟩ := p
        rw [ht, ← two_mul, pow_mul, (sq_eq_one_units a).mpr ha, one_pow]
      · rw [odd p, one_pow]
    refine ⟨signHom a b ((sq_eq_one_units a).mpr ha) an ((sq_eq_one_units b).mpr hb), ?_, ?_⟩
    · change a ^ (1 : ZMod n).val = a
      rw [ZMod.val_one, pow_one]
    · change b * a ^ (0 : ZMod n).val = b
      rw [ZMod.val_zero, pow_zero, mul_one]

/-- `x.grp.extensions.characters.16.solution`, part (c): for `0 < k < n/2` there is an irreducible
representation of dimension `2` with the stated character; these characters are different, and every
irreducible character of degree greater than `1` is one of them. -/
theorem dihedral_character_values (n : ℕ) [NeZero n] (hn : 3 ≤ n) (r : ℕ) (d : Fin r → ℕ)
    (τ : ∀ j, Representation ℂ (DihedralGroup n) (Fin (d j) → ℂ)) (h : Complete d τ) :
    let Val : ℕ → (DihedralGroup n → ℂ) → Prop := fun k χ =>
      (∀ j : ZMod n, χ (.r j) = ((2 * Real.cos (2 * Real.pi * j.val * k / n) : ℝ) : ℂ)) ∧
      ∀ j : ZMod n, χ (.sr j) = 0
    (∀ k, 0 < k → 2 * k < n → ∃ j, d j = 2 ∧ Val k (τ j).character) ∧
    (∀ j, 1 < d j → ∃ k, 0 < k ∧ 2 * k < n ∧ Val k (τ j).character) ∧
    (∀ k l, 0 < k → 2 * k < n → 0 < l → 2 * l < n → ∀ χ ψ, Val k χ → Val l ψ → χ = ψ → k = l) := by
  intro Val
  have : Fact (1 < n) := ⟨by omega⟩
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have angle (k : ℕ) (k0 : 0 < k) (k2 : 2 * k < n) :
      0 < 2 * Real.pi * k / n ∧ 2 * Real.pi * k / n < Real.pi := by
    have k0' : (0 : ℝ) < k := by exact_mod_cast k0
    have k2' : (2 : ℝ) * k < n := by exact_mod_cast k2
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ npos]
    nlinarith [Real.pi_pos]
  have distinct (k l : ℕ) (k0 : 0 < k) (k2 : 2 * k < n) (l0 : 0 < l) (l2 : 2 * l < n)
      (χ ψ : DihedralGroup n → ℂ) (vk : Val k χ) (vl : Val l ψ) (e : χ = ψ) : k = l := by
    have a := (vk.1 1).symm.trans ((congrFun e _).trans (vl.1 1))
    rw [ZMod.val_one, Complex.ofReal_inj, Nat.cast_one, mul_one] at a
    have a' := Real.strictAntiOn_cos.injOn
      ⟨(angle k k0 k2).1.le, (angle k k0 k2).2.le⟩ ⟨(angle l l0 l2).1.le, (angle l l0 l2).2.le⟩
      (mul_left_cancel₀ two_ne_zero a)
    rw [div_left_inj' npos.ne'] at a'
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') a'
  have exist (k : ℕ) (k0 : 0 < k) (k2 : 2 * k < n) : ∃ j, d j = 2 ∧ Val k (τ j).character := by
    set θ : ℝ := 2 * Real.pi * k / n with hθ
    let z : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)
    have zv : (z : ℂ) = Complex.exp (θ * Complex.I) := rfl
    have zi : ((z⁻¹ : ℂˣ) : ℂ) = Complex.exp (-θ * Complex.I) := by
      rw [Units.val_inv_eq_inv_val, zv, ← Complex.exp_neg, neg_mul]
    have zn : z ^ n = 1 := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, zv, ← Complex.exp_nat_mul, Units.val_one]
      have : (n : ℂ) * (θ * Complex.I) = k * (2 * Real.pi * Complex.I) := by
        have nc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        rw [hθ]; push_cast; field_simp
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    have zne : (z : ℂ) ≠ (z⁻¹ : ℂˣ) := by
      intro e
      rw [zv, zi] at e
      have := congrArg Complex.im e
      rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg] at this
      have s := Real.sin_pos_of_pos_of_lt_pi (angle k k0 k2).1 (angle k k0 k2).2
      linarith
    obtain ⟨j, ⟨e⟩⟩ := h.all 2 (planeRep z zn) (planeRep_irr z zn (by omega) zne)
    refine ⟨j, ?_, ?_, ?_⟩
    · have := e.toLinearEquiv.finrank_eq
      rwa [finrank_fin_fun, finrank_fin_fun, eq_comm] at this
    · intro i
      rw [← CharacterProperties.iso e, (planeRep_char z zn i).1, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, zv, zi, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have a : 2 * Real.pi * i.val * k / n = i.val * θ := by rw [hθ]; ring
      rw [a, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos]
      push_cast
      ring_nf
    · intro i
      rw [← CharacterProperties.iso e, (planeRep_char z zn i).2]
  refine ⟨exist, fun j hj => ?_, distinct⟩
  obtain ⟨m, hm, two, le, -⟩ := dihedral_degrees (by omega) h
  have m' : m = (n - 1) / 2 := by
    rcases Nat.even_or_odd n with p | p
    · rw [ite_eq_left p] at hm
      obtain ⟨t, ht⟩ := p
      omega
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr p)] at hm
      obtain ⟨t, ht⟩ := p
      omega
  let K := Finset.Ico 1 ((n + 1) / 2)
  have mem (k : K) : 0 < k.1 ∧ 2 * k.1 < n := by
    have := Finset.mem_Ico.mp k.2
    omega
  choose J hJ using fun k : K => exist k.1 (mem k).1 (mem k).2
  let F : K → {j // d j = 2} := fun k => ⟨J k, (hJ k).1⟩
  have inj : Function.Injective F := by
    intro a b e
    have e' : J a = J b := congrArg Subtype.val e
    refine Subtype.ext (distinct a.1 b.1 (mem a).1 (mem a).2 (mem b).1 (mem b).2 _ _
      (hJ a).2 (hJ b).2 ?_)
    rw [e']
  have bij : Function.Bijective F := by
    refine (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, ?_⟩
    rw [two, Nat.card_eq_fintype_card, Fintype.card_coe]
    simp only [K, Nat.card_Ico]
    omega
  have j2 : d j = 2 := by rcases le j with a | a <;> omega
  obtain ⟨k, hk⟩ := bij.2 ⟨j, j2⟩
  have : J k = j := congrArg Subtype.val hk
  exact ⟨k.1, (mem k).1, (mem k).2, this ▸ (hJ k).2⟩

/-! ### Exercise 17 -/

/-- The property of part (b). -/
def TwoTransitive (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ g : G, g • x = x' ∧ g • y = y'

lemma sum_fixed (G X : Type*) [Group G] [Fintype G] [MulAction G X] [Finite X] :
    ∑ g : G, Nat.card {x : X // g • x = x} =
      Nat.card (MulAction.orbitRel.Quotient G X) * Fintype.card G := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  have b := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  rw [Nat.card_eq_fintype_card, ← b]
  refine sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  rfl

lemma card_fixed_prod (G X : Type*) [Group G] [MulAction G X] [Finite X] (g : G) :
    Nat.card {p : X × X // g • p = p} = Nat.card {x : X // g • x = x} ^ 2 := by
  rw [sq, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun p => by
    rw [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]).trans
    (Equiv.subtypeProdEquivProd (p := fun x : X => g • x = x) (q := fun x : X => g • x = x)))

/-- `x.grp.extensions.characters.17.solution`, parts (a) and (b), with both remarks about
transitivity. -/
theorem permutation_square :
    (∀ (G : Type u) [Group G] [Fintype G] (X : Type) [MulAction G X] [Fintype X],
      ip (perm ℂ G X).character (perm ℂ G X).character =
        Nat.card (MulAction.orbitRel.Quotient G (X × X))) ∧
    (∀ (G : Type u) [Group G] [Fintype G] (X : Type) [MulAction G X] [Fintype X], 2 ≤ Fintype.card X →
      (MulAction.IsPretransitive G X →
        (ip (fun g => (perm ℂ G X).character g - 1) (fun g => (perm ℂ G X).character g - 1) = 1 ↔
          TwoTransitive G X) ∧
        ((∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
            (ρ : Representation ℂ G V), IsIrreducible ρ ∧
              ∀ g, ρ.character g = (perm ℂ G X).character g - 1) ↔ TwoTransitive G X)) ∧
      (TwoTransitive G X → MulAction.IsPretransitive G X)) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulAction G (Fin 2)),
      ¬ MulAction.IsPretransitive G (Fin 2) ∧ ¬ TwoTransitive G (Fin 2) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Representation ℂ G V), IsIrreducible ρ ∧
          ∀ g, ρ.character g = (perm ℂ G (Fin 2)).character g - 1) := by
  have partA (G : Type u) [Group G] [Fintype G] (X : Type) [MulAction G X] [Fintype X] :
      ip (perm ℂ G X).character (perm ℂ G X).character =
        Nat.card (MulAction.orbitRel.Quotient G (X × X)) := by
    have e (g : G) : (perm ℂ G X).character g * conj ((perm ℂ G X).character g) =
        (Nat.card {p : X × X // g • p = p} : ℂ) := by
      rw [PermutationCharacter.fixed_points, Complex.conj_natCast, card_fixed_prod]
      push_cast; ring
    unfold Shared.ip
    simp_rw [e]
    rw [← Nat.cast_sum, sum_fixed]
    push_cast
    rw [mul_comm (Nat.card (MulAction.orbitRel.Quotient G (X × X)) : ℂ),
      inv_mul_cancel_left₀ (Shared.card_ne G)]
  refine ⟨partA, fun G _ _ X _ _ h2 => ?_, ?_⟩
  · have ne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x0, y0, xy⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card X by omega)
    refine ⟨fun tr => ?_, fun tt => ⟨fun a b => ?_⟩⟩
    swap
    · obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card X by omega) a
      obtain ⟨y', hy'⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card X by omega) b
      obtain ⟨g, hg, -⟩ := tt a y b y' hy.symm hy'.symm
      exact ⟨g, hg⟩
    have one : Nat.card (MulAction.orbitRel.Quotient G X) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x0⟩⟩
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound (MulAction.exists_smul_eq G _ _)
    have inner : ip (fun g => (perm ℂ G X).character g - 1) (fun g => (perm ℂ G X).character g - 1)
        = (Nat.card (MulAction.orbitRel.Quotient G (X × X)) : ℂ) - 1 := by
      have e (g : G) : ((perm ℂ G X).character g - 1) * conj ((perm ℂ G X).character g - 1) =
          (Nat.card {p : X × X // g • p = p} : ℂ) - 2 * (Nat.card {x : X // g • x = x} : ℂ) + 1 := by
        rw [PermutationCharacter.fixed_points, map_sub, Complex.conj_natCast, map_one,
          card_fixed_prod]
        push_cast; ring
      unfold Shared.ip
      simp_rw [e]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_fixed,
        sum_fixed, one, sum_const, card_univ, nsmul_eq_mul]
      push_cast
      have := Shared.card_ne G
      field_simp
      ring
    have orbits : Nat.card (MulAction.orbitRel.Quotient G (X × X)) = 2 ↔ TwoTransitive G X := by
      let q : X × X → MulAction.orbitRel.Quotient G (X × X) := Quotient.mk _
      have qq (a b : X × X) : q a = q b ↔ ∃ g : G, g • b = a := by
        constructor
        · intro e
          exact Quotient.exact e
        · intro e
          exact Quotient.sound e
      have diag (a : X) : q (a, a) = q (x0, x0) := by
        rw [qq]
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x0 a
        exact ⟨g, by rw [Prod.smul_mk, hg]⟩
      have sep (a b : X) (hab : a ≠ b) : q (a, b) ≠ q (x0, x0) := by
        rw [Ne, qq]
        rintro ⟨g, hg⟩
        rw [Prod.smul_mk, Prod.mk.injEq] at hg
        exact hab (hg.1.symm.trans hg.2)
      have surj : Function.Surjective q := Quotient.mk_surjective
      constructor
      · intro c x y x' y' h h'
        have : Finite (MulAction.orbitRel.Quotient G (X × X)) := Quotient.finite _
        obtain ⟨a, b, ab, all⟩ := Nat.card_eq_two_iff.mp c
        have mem (z : MulAction.orbitRel.Quotient G (X × X)) : z = a ∨ z = b := by
          have : z ∈ ({a, b} : Set _) := by rw [all]; trivial
          simpa using this
        have eq : q (x', y') = q (x, y) := by
          have h1 := sep x y h
          have h2 := sep x' y' h'
          rcases mem (q (x0, x0)) with d0 | d0 <;> rcases mem (q (x, y)) with d1 | d1 <;>
            rcases mem (q (x', y')) with d2 | d2 <;> simp_all
        obtain ⟨g, hg⟩ := (qq _ _).mp eq
        rw [Prod.smul_mk, Prod.mk.injEq] at hg
        exact ⟨g, hg⟩
      · intro tt
        rw [Nat.card_eq_two_iff]
        refine ⟨q (x0, x0), q (x0, y0), (sep x0 y0 xy).symm, Set.eq_univ_of_forall fun z => ?_⟩
        obtain ⟨⟨a, b⟩, rfl⟩ := surj z
        by_cases hab : a = b
        · subst hab
          exact .inl (diag a)
        · refine .inr ((qq _ _).mpr ?_)
          obtain ⟨g, g1, g2⟩ := tt x0 y0 a b xy hab
          exact ⟨g, by rw [Prod.smul_mk, g1, g2]⟩
    have main : ip (fun g => (perm ℂ G X).character g - 1) (fun g => (perm ℂ G X).character g - 1) = 1 ↔
        TwoTransitive G X := by
      rw [inner, ← orbits, sub_eq_iff_eq_add, one_add_one_eq_two]
      norm_cast
    refine ⟨main, ?_⟩
    constructor
    · rintro ⟨V, _, _, _, ρ, irr, hρ⟩
      rw [← main, ← funext hρ]
      exact (CharacterDetermines.test (ρ := ρ)).mp irr
    · intro tt
      have hc (g : G) : (PermutationCharacter.S G X).toRepresentation.character g =
          (perm ℂ G X).character g - 1 := (PermutationCharacter.char_S G X g).2.2
      refine ⟨(PermutationCharacter.S G X).toSubmodule, inferInstance, inferInstance, inferInstance,
        (PermutationCharacter.S G X).toRepresentation, ?_, hc⟩
      rw [CharacterDetermines.test, funext hc]
      exact main.mpr tt
  · let G := (⊥ : Subgroup (Equiv.Perm (Fin 2)))
    have : Fintype G := Fintype.ofFinite _
    have trivial (g : G) (x : Fin 2) : g • x = x := by
      have : g = 1 := Subsingleton.elim _ _
      rw [this, one_smul]
    have hc (g : G) : (PermutationCharacter.S G (Fin 2)).toRepresentation.character g =
        (perm ℂ G (Fin 2)).character g - 1 := (PermutationCharacter.char_S G (Fin 2) g).2.2
    have one (g : G) : (perm ℂ G (Fin 2)).character g - 1 = 1 := by
      rw [PermutationCharacter.fixed_points,
        Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => trivial g x)), Nat.card_fin]
      norm_num
    refine ⟨G, inferInstance, this, inferInstance, ?_, ?_,
      (PermutationCharacter.S G (Fin 2)).toSubmodule, inferInstance, inferInstance, inferInstance, (PermutationCharacter.S G (Fin 2)).toRepresentation, ?_, hc⟩
    · intro tr
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (0 : Fin 2) 1
      rw [trivial] at hg
      exact absurd hg (by decide)
    · intro tt
      obtain ⟨g, hg, -⟩ := tt 0 1 1 0 (by decide) (by decide)
      rw [trivial] at hg
      exact absurd hg (by decide)
    · rw [CharacterDetermines.test]
      unfold Shared.ip
      simp_rw [hc, one, map_one, mul_one]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (Shared.card_ne G)]

/-- `D₄` acting on the corners `0, 1, 2, 3` of a square: `r i` sends `x` to `x - i` and `sr i` sends `x`
to `i - x`. -/
instance corners : MulAction (DihedralGroup 4) (ZMod 4) where
  smul g x := match g with
    | .r i => x - i
    | .sr i => i - x
  one_smul x := by
    change x - 0 = x
    rw [sub_zero]
  mul_smul g h x := by
    revert g h x
    decide

/-- `x.grp.extensions.characters.17.solution`, part (c): `⟨π, π⟩ = 3` and `π = 1 + λ + χ` with `λ`
linear, `λ r = -1`, `λ s = 1`, and `χ` irreducible of degree `2`. -/
theorem square_corners :
    ip (perm ℂ (DihedralGroup 4) (ZMod 4)).character (perm ℂ (DihedralGroup 4) (ZMod 4)).character = 3 ∧
    ∃ (l : DihedralGroup 4 →* ℂˣ) (ρ : Representation ℂ (DihedralGroup 4) (Fin 2 → ℂ)),
      l (.r 1) = -1 ∧ l (.sr 0) = 1 ∧ IsIrreducible ρ ∧ IsIrreducible (oneRep l) ∧
      IsIrreducible (oneRep (1 : DihedralGroup 4 →* ℂˣ)) ∧
      ∀ g, (perm ℂ (DihedralGroup 4) (ZMod 4)).character g =
        (oneRep (1 : DihedralGroup 4 →* ℂˣ)).character g + (oneRep l).character g + ρ.character g := by
  have fix (g : DihedralGroup 4) : Nat.card {x : ZMod 4 // g • x = x} =
      (univ.filter fun x : ZMod 4 => g • x = x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have m1 : (-1 : ℂˣ) ^ 2 = 1 := by simp
  have m4 : (-1 : ℂˣ) ^ 4 = 1 := Even.neg_one_pow (by decide)
  let l : DihedralGroup 4 →* ℂˣ := signHom (-1) 1 m1 m4 (one_pow 2)
  let z : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have z4 : z ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact Complex.I_pow_four)
  have zi : ((z⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
    rw [Units.val_inv_eq_inv_val]; exact Complex.inv_I
  have irr : IsIrreducible (planeRep z z4) := by
    refine planeRep_irr z z4 (by norm_num) ?_
    rw [zi]
    change Complex.I ≠ -Complex.I
    intro e
    have := congrArg Complex.im e
    norm_num at this
  have chr (l : DihedralGroup 4 →* ℂˣ) (g) : (oneRep l).character g = l g := by
    change LinearMap.trace ℂ (Fin 1 → ℂ) ((l g : ℂ) • LinearMap.id) = _
    rw [map_smul, LinearMap.trace_id, finrank_fin_fun, Nat.cast_one, smul_eq_mul, mul_one]
  refine ⟨?_, l, planeRep z z4, ?_, ?_, irr,
    Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.irreducible_of_line (finrank_fin_fun ℂ) _,
    Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.irreducible_of_line (finrank_fin_fun ℂ) _,
    fun g => ?_⟩
  · rw [permutation_square.{0}.1]
    have a := sum_fixed (DihedralGroup 4) (ZMod 4 × ZMod 4)
    have b : ∑ g : DihedralGroup 4, Nat.card {p : ZMod 4 × ZMod 4 // g • p = p} = 24 := by
      simp_rw [card_fixed_prod, fix]
      decide
    rw [b, DihedralGroup.card] at a
    have : Nat.card (MulAction.orbitRel.Quotient (DihedralGroup 4) (ZMod 4 × ZMod 4)) = 3 := by omega
    rw [this]; norm_num
  · change (-1 : ℂˣ) ^ (1 : ZMod 4).val = -1
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  · change (1 : ℂˣ) * (-1) ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero, mul_one]
  · rw [PermutationCharacter.fixed_points, fix, chr, chr]
    have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have I3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    have I3' : (-Complex.I) ^ 3 = Complex.I := by rw [Odd.neg_pow (by decide), I3, neg_neg]
    have I2' : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, I2]
    have v0 : (0 : ZMod 4).val = 0 := rfl
    have v1 : (1 : ZMod 4).val = 1 := rfl
    have v2 : (2 : ZMod 4).val = 2 := rfl
    have v3 : (3 : ZMod 4).val = 3 := rfl
    have all : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases g with i | i
    · have c : (univ.filter fun x : ZMod 4 => (DihedralGroup.r i) • x = x).card =
          if i = 0 then 4 else 0 := by revert i; decide
      rw [c, (planeRep_char z z4 i).1]
      change _ = ((1 : ℂˣ) : ℂ) + (((-1 : ℂˣ) ^ i.val : ℂˣ) : ℂ) + _
      simp only [Units.val_pow_eq_pow_val, zi, show (z : ℂ) = Complex.I from rfl, Units.val_neg,
        Units.val_one]
      have d1 : (1 : ZMod 4) ≠ 0 := by decide
      have d2 : (2 : ZMod 4) ≠ 0 := by decide
      have d3 : (3 : ZMod 4) ≠ 0 := by decide
      rcases all i with rfl | rfl | rfl | rfl <;>
        simp only [v0, v1, v2, v3, d1, d2, d3, if_true, if_false, I2, I2', I3, I3', pow_zero, pow_one] <;>
        norm_num
    · have c : (univ.filter fun x : ZMod 4 => (DihedralGroup.sr i) • x = x).card =
          if i = 0 ∨ i = 2 then 2 else 0 := by revert i; decide
      rw [c, (planeRep_char z z4 i).2, add_zero]
      change _ = ((1 : ℂˣ) : ℂ) + (((1 : ℂˣ) * (-1 : ℂˣ) ^ i.val : ℂˣ) : ℂ)
      simp only [one_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      have d1 : ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
      have d3 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
      rcases all i with rfl | rfl | rfl | rfl <;>
        simp only [v0, v1, v2, v3, d1, d3, true_or, or_true, if_true, if_false, pow_zero, pow_one] <;>
        norm_num

/-! ### Exercise 18 -/

/-- `x.grp.extensions.characters.18.solution`: five irreducible characters and `40` commuting pairs force
order `8` and `D₄` or `Q₈`, and both have the two properties. -/
theorem five_characters_forty_pairs :
    (∀ (G : Type u) [Group G] [Finite G] (d : Fin 5 → ℕ)
      (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)), Complete d τ →
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 40 →
      Nat.card G = 8 ∧ (Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2))) ∧
    (∃ (d : Fin 5 → ℕ) (τ : ∀ j, Representation ℂ (DihedralGroup 4) (Fin (d j) → ℂ)), Complete d τ) ∧
    Nat.card {p : DihedralGroup 4 × DihedralGroup 4 // p.1 * p.2 = p.2 * p.1} = 40 ∧
    (∃ (d : Fin 5 → ℕ) (τ : ∀ j, Representation ℂ (QuaternionGroup 2) (Fin (d j) → ℂ)), Complete d τ) ∧
    Nat.card {p : QuaternionGroup 2 × QuaternionGroup 2 // p.1 * p.2 = p.2 * p.1} = 40 ∧
    IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
  have pairs (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (c : (univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card = 40) (o : Fintype.card G = 8) :
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 40 ∧
      ∃ (d : Fin 5 → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)), Complete d τ := by
    have c' : Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 40 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, c]
    refine ⟨c', ?_⟩
    have k : Nat.card (ConjClasses G) * Nat.card G = 40 :=
      (card_comm_eq_card_conjClasses_mul_card G).symm.trans c'
    rw [Nat.card_eq_fintype_card (α := G), o] at k
    have five : Nat.card (ConjClasses G) = 5 := by omega
    obtain ⟨r, d, τ, h⟩ := complete_exists G
    obtain rfl : r = 5 := (characters_basis h).2.2.2.trans five
    exact ⟨d, τ, h⟩
  have D := pairs (DihedralGroup 4) (by decide) (by decide)
  have Q := pairs (QuaternionGroup 2) (by decide) (by decide)
  refine ⟨fun G _ _ d τ h c => ?_, D.2, D.1, Q.2, Q.1, ⟨fun e => ?_⟩⟩
  · have := Fintype.ofFinite G
    have five : Nat.card (ConjClasses G) = 5 := (characters_basis h).2.2.2.symm
    have k : Nat.card (ConjClasses G) * Nat.card G = 40 :=
      (card_comm_eq_card_conjClasses_mul_card G).symm.trans c
    rw [five] at k
    have o : Nat.card G = 8 := by omega
    refine ⟨o, Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight.pair_case o fun comm => ?_⟩
    have all : Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 64 := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun p : G × G => comm p.1 p.2), Nat.card_prod, o]
    omega
  · have a : (univ.filter fun x : DihedralGroup 4 => x ^ 2 = 1).card = 6 := by decide
    have b : (univ.filter fun x : QuaternionGroup 2 => x ^ 2 = 1).card = 2 := by decide
    have : (univ.filter fun x : DihedralGroup 4 => x ^ 2 = 1).card =
        (univ.filter fun x : QuaternionGroup 2 => x ^ 2 = 1).card := by
      refine card_equiv e.toEquiv fun x => ?_
      simp only [mem_filter, mem_univ, true_and, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
        ← map_pow, EmbeddingLike.map_eq_one_iff]
    omega

/-- x.grp.extensions.characters.11.solution: both parts together. -/
theorem sylow_class_both_parts :
    (∀ (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (_ha : 1 ≤ a)
    {G : Type u} [Group G] [Finite G] (hG : Nat.card G = p ^ a * q ^ b)
    (P : Sylow p G) (z : G) (hz : z ∈ (P : Subgroup G)) (hc : ∀ x ∈ (P : Subgroup G), x * z = z * x),
    (P : Subgroup G) ≤ Subgroup.centralizer {z} ∧
    (Subgroup.centralizer {z}).index ∣ (P : Subgroup G).index ∧
    (P : Subgroup G).index = q ^ b ∧
    Nat.card {x : G // IsConj z x} = (Subgroup.centralizer {z}).index ∧
    ∃ k, Nat.card {x : G // IsConj z x} = q ^ k) ∧
    (
    Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 ∧ Nat.card P4 = 2 ^ 3 ∧
    Equiv.swap 0 2 ∈ P4 ∧
    Nat.card {x : Equiv.Perm (Fin 4) // IsConj (Equiv.swap 0 2) x} = 6 ∧
    (∀ x : Equiv.Perm (Fin 4), IsConj (Equiv.swap 0 2) x ↔ x.IsSwap) ∧
    (¬ ∃ k, (6 : ℕ) = 3 ^ k) ∧
    Equiv.swap 0 2 * finRotate 4 ≠ finRotate 4 * Equiv.swap (0 : Fin 4) 2 ∧
    (∀ x, (x ∈ P4 ∧ ∀ y ∈ P4, y * x = x * y) ↔ x = 1 ∨ x = Equiv.swap 0 2 * Equiv.swap 1 3) ∧
    Nat.card {x : Equiv.Perm (Fin 4) // IsConj (Equiv.swap 0 2 * Equiv.swap 1 3) x} = 3) :=
  ⟨@sylow_centre_class, @sylow_noncentral_example⟩

/-- x.grp.extensions.characters.16.solution: both parts together. -/
theorem dihedral_degrees_and_values :
    (
    (HasDegrees (DihedralGroup 3) {1, 1, 2} ∧ HasDegrees (DihedralGroup 4) {1, 1, 1, 1, 2} ∧
      HasDegrees (DihedralGroup 5) {1, 1, 2, 2} ∧ HasDegrees (DihedralGroup 6) {1, 1, 1, 1, 2, 2}) ∧
    ∀ (n : ℕ), 3 ≤ n →
      HasDegrees (DihedralGroup n) (Multiset.replicate (if Even n then 4 else 2) 1 +
        Multiset.replicate ((n - 1) / 2) 2) ∧
      Nat.card (DihedralGroup n →* ℂˣ) = (if Even n then 4 else 2) ∧
      (∀ f : DihedralGroup n →* ℂˣ, (f (.r 1) = 1 ∨ f (.r 1) = -1) ∧ (f (.sr 0) = 1 ∨ f (.sr 0) = -1) ∧
        (Odd n → f (.r 1) = 1)) ∧
      (∀ a b : ℂˣ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (Odd n → a = 1) →
        ∃ f : DihedralGroup n →* ℂˣ, f (.r 1) = a ∧ f (.sr 0) = b)) ∧
    (∀ (n : ℕ) [NeZero n] (hn : 3 ≤ n) (r : ℕ) (d : Fin r → ℕ)
    (τ : ∀ j, Representation ℂ (DihedralGroup n) (Fin (d j) → ℂ)) (h : Complete d τ),
    let Val : ℕ → (DihedralGroup n → ℂ) → Prop := fun k χ =>
      (∀ j : ZMod n, χ (.r j) = ((2 * Real.cos (2 * Real.pi * j.val * k / n) : ℝ) : ℂ)) ∧
      ∀ j : ZMod n, χ (.sr j) = 0
    (∀ k, 0 < k → 2 * k < n → ∃ j, d j = 2 ∧ Val k (τ j).character) ∧
    (∀ j, 1 < d j → ∃ k, 0 < k ∧ 2 * k < n ∧ Val k (τ j).character) ∧
    (∀ k l, 0 < k → 2 * k < n → 0 < l → 2 * l < n → ∀ χ ψ, Val k χ → Val l ψ → χ = ψ → k = l)) :=
  ⟨@dihedral_character_degrees, @dihedral_character_values⟩

/-- x.grp.extensions.characters.17.solution: both parts together. -/
theorem permutation_square_and_corners :
    (
    (∀ (G : Type u) [Group G] [Fintype G] (X : Type) [MulAction G X] [Fintype X],
      ip (perm ℂ G X).character (perm ℂ G X).character =
        Nat.card (MulAction.orbitRel.Quotient G (X × X))) ∧
    (∀ (G : Type u) [Group G] [Fintype G] (X : Type) [MulAction G X] [Fintype X], 2 ≤ Fintype.card X →
      (MulAction.IsPretransitive G X →
        (ip (fun g => (perm ℂ G X).character g - 1) (fun g => (perm ℂ G X).character g - 1) = 1 ↔
          TwoTransitive G X) ∧
        ((∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
            (ρ : Representation ℂ G V), IsIrreducible ρ ∧
              ∀ g, ρ.character g = (perm ℂ G X).character g - 1) ↔ TwoTransitive G X)) ∧
      (TwoTransitive G X → MulAction.IsPretransitive G X)) ∧
    (∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulAction G (Fin 2)),
      ¬ MulAction.IsPretransitive G (Fin 2) ∧ ¬ TwoTransitive G (Fin 2) ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Representation ℂ G V), IsIrreducible ρ ∧
          ∀ g, ρ.character g = (perm ℂ G (Fin 2)).character g - 1)) ∧
    (
    ip (perm ℂ (DihedralGroup 4) (ZMod 4)).character (perm ℂ (DihedralGroup 4) (ZMod 4)).character = 3 ∧
    ∃ (l : DihedralGroup 4 →* ℂˣ) (ρ : Representation ℂ (DihedralGroup 4) (Fin 2 → ℂ)),
      l (.r 1) = -1 ∧ l (.sr 0) = 1 ∧ IsIrreducible ρ ∧ IsIrreducible (oneRep l) ∧
      IsIrreducible (oneRep (1 : DihedralGroup 4 →* ℂˣ)) ∧
      ∀ g, (perm ℂ (DihedralGroup 4) (ZMod 4)).character g =
        (oneRep (1 : DihedralGroup 4 →* ℂˣ)).character g + (oneRep l).character g + ρ.character g) :=
  ⟨@permutation_square, @square_corners⟩

end Arche.Lessons.Sol.L5.B7
