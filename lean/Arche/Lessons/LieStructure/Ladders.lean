import Arche.Lessons.LieRepresentations.Reducible

/-! What `ring.lie-structure.roots.proof` uses of `ring.lie.sl2` and `ring.lie.sl2-reducible`:
three operators with the relations of `sl₂(ℂ)` on a space of finite dimension, and the weights of
their ladders. -/
namespace Arche.Lessons.LieStructure.Ladders
open Module LieAlgebras.Sl2 LieRepresentations
attribute [local instance 100] LieRing.ofAssociativeRing

section Pick
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- An eigenvector in a sum of spaces with different eigenvalues lies in one of them. -/
lemma pick {T : End ℂ V} {W : ι → Submodule ℂ V} {g : ι → ℂ} (hg : Function.Injective g)
    (hW : ∀ i, ∀ x ∈ W i, T x = g i • x) {x : V} (hx : x ∈ ⨆ i, W i) (nx : x ≠ 0) {a : ℂ}
    (ha : T x = a • x) : ∃ i, a = g i ∧ x ∈ W i := by
  classical
  obtain ⟨u, hu, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp W x).mp hx
  have li : LinearIndependent ℂ fun i : u.support => u i :=
    End.eigenvectors_linearIndependent' T (fun i : u.support => g i)
      (hg.comp Subtype.val_injective) _ fun i =>
        ⟨End.mem_eigenspace_iff.mpr (hW i _ (hu i)), Finsupp.mem_support_iff.mp i.2⟩
  have sm : x = ∑ i : u.support, u i := by
    rw [← hs, Finsupp.sum, ← Finset.sum_coe_sort]
  have z : ∑ i : u.support, (g i - a) • u i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← Finset.smul_sum, ← sm, ← ha, sm, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => (hW i _ (hu i)).symm
  have all := Fintype.linearIndependent_iff.mp li _ z
  obtain ⟨i⟩ : Nonempty u.support := by
    by_contra e
    rw [not_nonempty_iff] at e
    exact nx (by rw [sm, Finset.univ_eq_empty, Finset.sum_empty])
  have gi := sub_eq_zero.mp (all i)
  refine ⟨i, gi.symm, ?_⟩
  have : x = u i := by
    rw [sm]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    exact absurd (Subtype.ext (hg ((sub_eq_zero.mp (all j)).trans gi.symm))) hj
  rw [this]; exact hu i
end Pick

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H E F : End ℂ V}
  (rhe : ∀ x, H (E x) = E (H x) + (2 : ℂ) • E x)
  (rhf : ∀ x, H (F x) = F (H x) + (-2 : ℂ) • F x)
  (ref : ∀ x, E (F x) = F (E x) + H x)

omit [FiniteDimensional ℂ V] in
lemma chain_mem {A : End ℂ V} {S : Submodule ℂ V} (hS : stable A S) {x : V} (hx : x ∈ S) (n : ℕ) :
    chain A x n ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hS ih

omit [FiniteDimensional ℂ V] in
lemma chain_ne {A : End ℂ V} {x : V} {m : ℕ} (h : chain A x m ≠ 0) {k : ℕ} (hk : k ≤ m) :
    chain A x k ≠ 0 := by
  intro z
  apply h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear h hk
  induction j with
  | zero => exact z
  | succ j ih => change A (chain A x (k + j)) = 0; rw [ih, map_zero]

include rhe rhf ref in
/-- A vector `x ≠ 0` with the weight `a` in an invariant `S` gives a ladder in `S` with the
top `m = a + 2 i`, so all `m - 2 k` with `k ≤ m` are weights in `S`. -/
lemma contains {S : Submodule ℂ V} (sE : stable E S) (sF : stable F S) {x : V} (hx : x ∈ S)
    (nx : x ≠ 0) {a : ℂ} (ha : H x = a • x) :
    ∃ m i : ℕ, a = m - 2 * i ∧ ∀ k ≤ m, ∃ y ∈ S, y ≠ 0 ∧ H y = ((m : ℂ) - 2 * k) • y := by
  obtain ⟨n, hn, hz⟩ := last H E 2 two_ne_zero rhe ha nx
  have hv := shift H E 2 rhe ha n
  obtain ⟨m, hm, top, -, wt, -⟩ := ladder H E F rhf ref hv hz hn
  have mem := chain_mem sE hx n
  refine ⟨m, n, by rw [← hm]; ring, fun k hk => ⟨_, chain_mem sF mem k, chain_ne top hk, ?_⟩⟩
  rw [wt, hm]

include rhe rhf ref in
/-- Every invariant subspace has an invariant complement (`ring.lie-representations.weyl`). -/
lemma complement (S : Submodule ℂ V) (sH : stable H S) (sE : stable E S) (sF : stable F S) :
    ∃ S' : Submodule ℂ V, IsCompl S S' ∧ stable H S' ∧ stable E S' ∧ stable F S' := by
  let φ := Sl2Model.act H E F rhe rhf ref
  let _ : LieRingModule Sl2Model.L V := LieRingModule.compLieHom V φ
  let _ : LieModule ℂ Sl2Model.L V := LieModule.compLieHom V φ
  have ah (x : V) : ⁅Sl2Model.h, x⁆ = H x :=
    LinearMap.congr_fun (Sl2Model.act_h H E F rhe rhf ref) x
  have ae (x : V) : ⁅Sl2Model.e, x⁆ = E x :=
    LinearMap.congr_fun (Sl2Model.act_e H E F rhe rhf ref) x
  have af (x : V) : ⁅Sl2Model.f, x⁆ = F x :=
    LinearMap.congr_fun (Sl2Model.act_f H E F rhe rhf ref) x
  let N := Sl2Model.ofStable S (fun x hx => by rw [ah]; exact sH hx)
    (fun x hx => by rw [ae]; exact sE hx) (fun x hx => by rw [af]; exact sF hx)
  obtain ⟨N', hN⟩ := (Weyl.weyl (V := V) Reducible.noSolvable).1 N
  refine ⟨N'.toSubmodule, LieSubmodule.isCompl_toSubmodule.mpr hN, ?_, ?_, ?_⟩
  · intro x hx; rw [Submodule.mem_comap, ← ah]; exact N'.lie_mem hx
  · intro x hx; rw [Submodule.mem_comap, ← ae]; exact N'.lie_mem hx
  · intro x hx; rw [Submodule.mem_comap, ← af]; exact N'.lie_mem hx

include rhe rhf ref in
/-- If all weights are integers of one parity and have the multiplicity one, then there is a
single ladder: two of them would both have the weight 0 or both the weight 1. -/
theorem single [Nontrivial V] (p : ℕ) (hp : p < 2)
    (parity : ∀ (a : ℂ) (x : V), x ≠ 0 → H x = a • x → ∃ k : ℤ, a = (p : ℂ) + 2 * k)
    (one : ∀ x y, x ≠ 0 → H x = (p : ℂ) • x → H y = (p : ℂ) • y → ∃ c : ℂ, y = c • x) :
    ∃ (m : ℕ) (v : V), chain F v m ≠ 0 ∧ chain F v (m + 1) = 0 ∧
      (∀ k : ℕ, H (chain F v k) = ((m : ℂ) - 2 * k) • chain F v k) ∧
      (∀ k : ℕ, E (chain F v (k + 1)) = ((k + 1 : ℂ) * (m - k)) • chain F v k) ∧
      ⨆ i : Fin (m + 1), Submodule.span ℂ {chain F v i} = ⊤ := by
  -- an invariant subspace that is not zero has the weight p
  have low (S : Submodule ℂ V) (sE : stable E S) (sF : stable F S) (x : V) (hx : x ∈ S) (nx : x ≠ 0)
      (a : ℂ) (ha : H x = a • x) : ∃ y ∈ S, y ≠ 0 ∧ H y = (p : ℂ) • y := by
    obtain ⟨m, i, e, all⟩ := contains rhe rhf ref sE sF hx nx ha
    obtain ⟨k, hk⟩ := parity a x nx ha
    have : (m : ℤ) = p + 2 * (k + i) := by
      have : (m : ℂ) = p + 2 * (k + i) := by linear_combination hk - e
      exact_mod_cast this
    obtain ⟨y, hy, ny, wy⟩ := all ((m - p) / 2) (by omega)
    refine ⟨y, hy, ny, ?_⟩
    have q : (m : ℤ) - 2 * ((m - p) / 2 : ℕ) = p := by omega
    have q' : (m : ℂ) - 2 * ((m - p) / 2 : ℕ) = p := by exact_mod_cast q
    rw [wy, q']
  obtain ⟨a, v, nv, ev, hv⟩ := highest H E rhe
  obtain ⟨m, rfl, top, bot, wt, up⟩ := ladder H E F rhf ref hv ev nv
  refine ⟨m, v, top, bot, wt, up, ?_⟩
  set S := ⨆ i : Fin (m + 1), Submodule.span ℂ {chain F v i} with hS
  have inS (k : ℕ) : chain F v k ∈ S := by
    by_cases hk : k ≤ m
    · exact Submodule.mem_iSup_of_mem (⟨k, by omega⟩ : Fin (m + 1))
        (Submodule.mem_span_singleton_self _)
    · have : chain F v k = 0 := by
        by_contra ne
        exact chain_ne ne (show m + 1 ≤ k by omega) bot
      rw [this]; exact S.zero_mem
  have st (A : End ℂ V) (hA : ∀ k, A (chain F v k) ∈ S) : stable A S := by
    rw [stable, hS, iSup_le_iff]
    intro i
    rw [Submodule.span_singleton_le_iff_mem]
    exact hA i
  have sH : stable H S := st H fun k => by rw [wt]; exact S.smul_mem _ (inS k)
  have sF : stable F S := st F fun k => inS (k + 1)
  have sE : stable E S := st E fun k => by
    cases k with
    | zero => change E v ∈ S; rw [ev]; exact S.zero_mem
    | succ k => rw [up]; exact S.smul_mem _ (inS k)
  obtain ⟨S', co, sH', sE', sF'⟩ := complement rhe rhf ref S sH sE sF
  -- the complement is zero
  have z : S' = ⊥ := by
    by_contra ne
    have : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.mpr ne
    obtain ⟨b, hb⟩ := End.exists_eigenvalue (H.restrict sH')
    obtain ⟨⟨x, hx⟩, he, nx⟩ := hb.exists_hasEigenvector
    have wx : H x = b • x := congrArg Subtype.val (End.mem_eigenspace_iff.mp he)
    obtain ⟨y, hy, ny, wy⟩ := low S' sE' sF' x hx (fun z => nx (Subtype.ext z)) b wx
    obtain ⟨u, hu, nu, wu⟩ := low S sE sF v (inS 0) nv m hv
    obtain ⟨c, rfl⟩ := one u y nu wu wy
    exact ny (Submodule.disjoint_def.mp co.disjoint _ (S.smul_mem c hu) hy)
  have := co.sup_eq_top
  rwa [z, sup_bot_eq] at this

end Arche.Lessons.LieStructure.Ladders
