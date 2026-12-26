import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

/-!
# The numbers of homomorphisms from the finite groups determine a finite group
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.CountInjective

universe u v w

/-- The injective homomorphisms. -/
abbrev Inj (L T : Type*) [Group L] [Group T] := {f : L →* T // Function.Injective f}

/-- The normal subgroups. -/
abbrev Normals (L : Type*) [Group L] := {N : Subgroup L // N.Normal}

instance {L : Type*} [Group L] (N : Normals L) : N.1.Normal := N.2

section Sorting

variable {L T : Type*} [Group L] [Group T]

/-- The homomorphisms with kernel `N` are the `ψ ∘ π` with `ψ : L/N → T` injective. -/
def withKernel (N : Normals L) :
    {f : L →* T // (⟨f.ker, inferInstance⟩ : Normals L) = N} ≃ Inj (L ⧸ N.1) T where
  toFun f :=
    have ker : f.1.ker = N.1 := congrArg Subtype.val f.2
    ⟨QuotientGroup.lift N.1 f.1 fun _ hx => MonoidHom.mem_ker.1 (ker.symm ▸ hx),
      (injective_iff_map_eq_one _).2 fun c hc => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
        exact (QuotientGroup.eq_one_iff x).2 (ker ▸ MonoidHom.mem_ker.2 hc)⟩
  invFun ψ := ⟨ψ.1.comp (QuotientGroup.mk' N.1), Subtype.ext (Subgroup.ext fun x => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_eq_one_iff _ ψ.2]
    exact QuotientGroup.eq_one_iff x)⟩
  left_inv _ := rfl
  right_inv ψ := Subtype.ext (QuotientGroup.monoidHom_ext _ rfl)

instance [Finite L] [Finite T] : Finite (L →* T) :=
  Finite.of_injective (fun f => (f : L → T)) DFunLike.coe_injective

/-- `(∗)`: `hom(L, T) = ∑_N inj(L/N, T)`. -/
theorem count_by_kernel [Finite L] [Finite T] [Fintype (Normals L)] :
    Nat.card (L →* T) = ∑ N : Normals L, Nat.card (Inj (L ⧸ N.1) T) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv
    fun f : L →* T => (⟨f.ker, inferInstance⟩ : Normals L)).symm.trans
      (Equiv.sigmaCongrRight withKernel))

/-- Injective homomorphisms from isomorphic groups. -/
def injCongr {L' : Type*} [Group L'] (e : L ≃* L') : Inj L T ≃ Inj L' T where
  toFun f := ⟨f.1.comp e.symm.toMonoidHom, f.2.comp e.symm.injective⟩
  invFun f := ⟨f.1.comp e.toMonoidHom, f.2.comp e.injective⟩
  left_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.1 (e.symm_apply_apply x))
  right_inv f := Subtype.ext (MonoidHom.ext fun x => congrArg f.1 (e.apply_symm_apply x))

/-- The term of the trivial subgroup set apart. -/
theorem count_inj [Finite L] [Finite T] [Fintype (Normals L)] [DecidableEq (Normals L)] :
    ∑ N ∈ Finset.univ.erase (⟨⊥, inferInstance⟩ : Normals L), Nat.card (Inj (L ⧸ N.1) T) +
      Nat.card (Inj L T) = Nat.card (L →* T) := by
  rw [count_by_kernel, ← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨⊥, inferInstance⟩ : Normals L)),
    Nat.card_congr (injCongr (T := T) (QuotientGroup.quotientBot (G := L)))]

/-- Lagrange: `|L/N| < |L|` for `N ≠ {e}`. -/
theorem card_quotient_lt [Finite L] {N : Subgroup L} (h : N ≠ ⊥) :
    Nat.card (L ⧸ N) < Nat.card L := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).2 h)

end Sorting

variable {G : Type u} {H : Type v} [Group G] [Group H] [Finite G] [Finite H]

/-- Step 2, by strong induction on the order of `L`. -/
theorem equal_injective_counts (bound : ℕ)
    (same : ∀ (L : Type w) [Group L] [Finite L], Nat.card L ≤ bound →
      Nat.card (L →* G) = Nat.card (L →* H)) (m : ℕ) :
    ∀ (L : Type w) [Group L] [Finite L], Nat.card L = m → m ≤ bound →
      Nat.card (Inj L G) = Nat.card (Inj L H) := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L _ _ card le
    have : Finite (Normals L) := Finite.of_injective (fun N => (N.1 : Set L))
      fun _ _ e => Subtype.ext (SetLike.coe_injective e)
    let : Fintype (Normals L) := Fintype.ofFinite _
    have total := same L (card.trans_le le)
    rw [← count_inj, ← count_inj] at total
    refine Nat.add_left_cancel (total.trans (congrArg (· + _) ?_))
    refine Finset.sum_congr rfl fun N hN => ?_
    have smaller : Nat.card (L ⧸ N.1) < m :=
      (card_quotient_lt fun h => (Finset.mem_erase.1 hN).1 (Subtype.ext h)).trans_eq card
    exact (ih _ smaller (L ⧸ N.1) rfl (smaller.le.trans le)).symm

/-- The identity of `T` is injective, so equal counts of injections give an injection `T → T'`. The
test group is a copy of `T` in the universe of the test groups. -/
theorem exists_injective {T T' : Type*} [Group T] [Group T'] [Finite T] [Finite T']
    (same : ∀ (L : Type w) [Group L] [Finite L], Nat.card L = Nat.card T →
      Nat.card (Inj L T) = Nat.card (Inj L T')) :
    ∃ f : T →* T', Function.Injective f := by
  let e : Shrink.{w} T ≃* T := Shrink.mulEquiv
  let : Finite (Shrink.{w} T) := Finite.of_equiv T e.symm.toEquiv
  have count := same (Shrink.{w} T) (Nat.card_congr e.toEquiv)
  rw [Nat.card_congr (injCongr e), Nat.card_congr (injCongr e)] at count
  let : Nonempty (Inj T T) := ⟨⟨MonoidHom.id T, fun _ _ h => h⟩⟩
  have pos : 0 < Nat.card (Inj T T') := count ▸ Nat.card_pos
  exact ⟨_, (Nat.card_pos_iff.1 pos).1.some.2⟩

/-- Certifies `grp.products.hom-counts-determine-group.proof-count-injective-homomorphisms`: finite
groups `G` and `H` with `hom(L, G) = hom(L, H)` for every finite group `L` with
`|L| ≤ max(|G|, |H|)` are isomorphic. The groups `L` may be taken from any one universe. -/
theorem hom_counts_determine_group
    (same : ∀ (L : Type w) [Group L] [Finite L], Nat.card L ≤ max (Nat.card G) (Nat.card H) →
      Nat.card (L →* G) = Nat.card (L →* H)) : Nonempty (G ≃* H) := by
  have inj := equal_injective_counts _ same
  obtain ⟨f, hf⟩ := exists_injective fun (L : Type w) _ _ card =>
    inj _ L card (le_max_left (Nat.card G) (Nat.card H))
  obtain ⟨g, hg⟩ := exists_injective fun (L : Type w) _ _ card =>
    (inj _ L card (le_max_right (Nat.card G) (Nat.card H))).symm
  have order : Nat.card G = Nat.card H :=
    le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective g hg)
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, order⟩)⟩

end Arche.Lessons.GroupProofs.ProductsDirect3.CountInjective
