import Mathlib

namespace Arche.Lessons.Trees.FalseEmbeds

abbrev C (n : ℕ) := Multiplicative (ZMod n)
def reduce (n : ℕ) : Multiplicative ℤ →* C n :=
  AddMonoidHom.toMultiplicative (Int.castRingHom (ZMod n)).toAddMonoidHom

def gen (n : ℕ) : C n := Multiplicative.ofAdd 1

lemma powers (n : ℕ) (k : ℕ) :
    gen n ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  change Multiplicative.ofAdd (1 : ZMod n) ^ k = _
  rw [← ofAdd_nsmul, nsmul_one]

lemma kills {n : ℕ} [NeZero n] {P : Type*} [Group P] (f : C n →* P)
    (h : f (gen n) = 1) (x : C n) : f x = 1 := by
  have hx : gen n ^ x.toAdd.val = x := by rw [powers, ZMod.natCast_zmod_val]; rfl
  rw [← hx, map_pow, h, one_pow]

-- Joint generation and agreement are the only pushout properties used here.
/-- grp.trees.false-embeds.witness. -/
theorem collapse {P : Type*} [Group P] (f : C 2 →* P) (g : C 3 →* P)
    (agree : f.comp (reduce 2) = g.comp (reduce 3))
    (generate : ∀ N : Subgroup P, f.range ≤ N → g.range ≤ N → N = ⊤) :
    Subsingleton P ∧ ¬ Function.Injective f ∧ ¬ Function.Injective g := by
  have eq : f (gen 2) = g (gen 3) := by
    have := DFunLike.congr_fun agree (Multiplicative.ofAdd (1 : ℤ))
    change f (Multiplicative.ofAdd ((1 : ℤ) : ZMod 2)) =
      g (Multiplicative.ofAdd ((1 : ℤ) : ZMod 3)) at this
    simpa [gen] using this
  have sq : f (gen 2) ^ 2 = 1 := by
    rw [← map_pow, show gen 2 ^ 2 = 1 by decide, map_one]
  have cube : f (gen 2) ^ 3 = 1 := by
    rw [eq, ← map_pow, show gen 3 ^ 3 = 1 by decide, map_one]
  rw [pow_succ, sq, one_mul] at cube
  have other := eq.symm.trans cube
  have trivial := generate ⊥
    (by rintro _ ⟨x, rfl⟩; exact kills f cube x)
    (by rintro _ ⟨x, rfl⟩; exact kills g other x)
  have all (p : P) : p = 1 := Subgroup.mem_bot.mp (by rw [trivial]; trivial)
  exact ⟨⟨fun x y => (all x).trans (all y).symm⟩,
    fun hf => (show gen 2 ≠ 1 by decide) (hf (cube.trans (map_one f).symm)),
    fun hg => (show gen 3 ≠ 1 by decide) (hg (other.trans (map_one g).symm))⟩

/-- grp.trees.false-embeds.witness, the trivial second factor. -/
theorem trivialFactor {A G P : Type*} [Group A] [Group G] [Group P]
    (a : A →* G) (f : G →* P) (onto : Function.Surjective f)
    (agree : ∀ x, f (a x) = 1)
    (lift : ∀ N : Subgroup G, ∀ [N.Normal], (∀ x, a x ∈ N) →
      ∃ l : P →* G ⧸ N, l.comp f = QuotientGroup.mk' N) :
    Nonempty ((G ⧸ Subgroup.normalClosure (Set.range a)) ≃* P) := by
  let N := Subgroup.normalClosure (Set.range a)
  obtain ⟨l, hl⟩ := lift N (fun x => Subgroup.subset_normalClosure (Set.mem_range_self x))
  have ker : f.ker = N := by
    apply le_antisymm
    · intro x hx
      rw [← QuotientGroup.ker_mk' N, ← hl, MonoidHom.mem_ker, MonoidHom.comp_apply,
        MonoidHom.mem_ker.mp hx, map_one]
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x, rfl⟩
      exact agree x
  change Nonempty ((G ⧸ N) ≃* P)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)⟩

open Monoid PushoutI

def moduli (i : Bool) : ℕ := if i then 3 else 2
abbrev factors (i : Bool) := C (moduli i)
def diagram (i : Bool) : Multiplicative ℤ →* factors i := reduce (moduli i)

/-- grp.trees.false-embeds.witness instantiated at the actual pushout. -/
theorem witness :
    Subsingleton (PushoutI diagram) ∧ ¬ Function.Injective (of (φ := diagram) false) ∧
      ¬ Function.Injective (of (φ := diagram) true) := by
  apply collapse (of (φ := diagram) false) (of (φ := diagram) true)
  · exact (of_comp_eq_base (φ := diagram) false).trans
      (of_comp_eq_base (φ := diagram) true).symm
  intro N left right
  apply (Subgroup.eq_top_iff' N).mpr
  intro p
  induction p using PushoutI.induction_on with
  | of i g =>
    cases i
    · exact left ⟨g,rfl⟩
    · exact right ⟨g,rfl⟩
  | base z => exact left ⟨diagram false z,of_apply_eq_base diagram false z⟩
  | mul x y hx hy => exact N.mul_mem hx hy

end Arche.Lessons.Trees.FalseEmbeds
