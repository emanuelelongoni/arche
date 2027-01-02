import Arche.Lessons.GroupProofs.FreeWords1.Shared
import Arche.Lessons.GroupProofs.FreeUniversal2.MapsBetween
import TauCeti.GroupTheory.FreeGroup.PingPong
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Int.TypeTags

/-! The conjugates `b ^ n a b ^ (-n)` in `F(a, b)` are a free basis of the normal closure of `a`:
ping-pong on the reduced words. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeCentralisers1.Conjugates

open FreeGroup FreeWords1.Shared
open scoped Pointwise

/-- The free group on two symbols. -/
abbrev F := FreeGroup (Fin 2)

/-- The symbols `a` and `b`. -/
def a : F := of 0
@[inherit_doc a] def b : F := of 1

/-- `c_n = b ^ n a b ^ (-n)`. -/
def c (n : ℤ) : F := b ^ n * a * b ^ (-n)

/-- The block `x ^ n` as a word. -/
def block (x : Fin 2) (n : ℤ) : List (Fin 2 × Bool) := List.replicate n.natAbs (x, decide (0 ≤ n))

theorem mk_block (x : Fin 2) (n : ℤ) : FreeGroup.mk (block x n) = of x ^ n := by
  rw [block, ← toWord_of_zpow, mk_toWord]

theorem block_reduced (x : Fin 2) (n : ℤ) : IsReduced (block x n) := by
  rw [block, ← toWord_of_zpow]
  exact isReduced_toWord

theorem block_ne_nil {x : Fin 2} {n : ℤ} (hn : n ≠ 0) : block x n ≠ [] := by
  simpa [block] using hn

theorem mem_block {x : Fin 2} {n : ℤ} {y : Fin 2 × Bool} (h : y ∈ block x n) : y.1 = x := by
  rw [List.eq_of_mem_replicate h]

/-- `X_n`: the reduced words that are `b ^ n` followed by a letter `a` or `a⁻¹` and any word. -/
def Xset (n : ℤ) : Set F := {g | ∃ (ε : Bool) (r : List (Fin 2 × Bool)),
  g.toWord = block 1 n ++ (0, ε) :: r}

/-- The block before the first letter `a` or `a⁻¹` is determined by the word. -/
theorem block_unique {m n : ℤ} {ε ε' : Bool} {r r' : List (Fin 2 × Bool)}
    (h : block 1 m ++ (0, ε) :: r = block 1 n ++ (0, ε') :: r') : m = n := by
  have key : ∀ (k : ℤ) (δ : Bool) (s : List (Fin 2 × Bool)),
      (block 1 k ++ (0, δ) :: s).takeWhile (fun y => y.1 = 1) = block 1 k := fun k δ s => by
    rw [List.takeWhile_append_of_pos (fun y hy => by simpa using mem_block hy)]
    simp
  have e : block 1 m = block 1 n := by rw [← key m ε r, h, key]
  have : (of 1 : F) ^ m = of 1 ^ n := by rw [← mk_block, e, mk_block]
  exact IsMulTorsionFree.zpow_right_injective (of_ne_one 1) this

/-- `c_n ^ k = b ^ n a ^ k b ^ (-n)`. -/
theorem c_zpow (n k : ℤ) : c n ^ k = b ^ n * a ^ k * b ^ (-n) := by
  rw [c, zpow_neg, conj_zpow]

/-- `c_n ^ k X_m ⊆ X_n` for `m ≠ n` and `k ≠ 0`: the word `b ^ n a ^ k b ^ (m - n) a ^ ε r'` is
reduced. -/
theorem moves {m n k : ℤ} (hmn : n ≠ m) (hk : k ≠ 0) {g : F} (hg : g ∈ Xset m) :
    c n ^ k * g ∈ Xset n := by
  obtain ⟨ε, r, h⟩ := hg
  have tail : IsReduced ((0, ε) :: r) :=
    (h ▸ isReduced_toWord : IsReduced (block 1 m ++ (0, ε) :: r)).infix
      ⟨block 1 m, [], by simp⟩
  -- letters with different symbols are not inverse to one another
  have join {u v : List (Fin 2 × Bool)} (hu : IsReduced u) (hv : IsReduced v)
      (ne : ∀ y ∈ u.getLast?, ∀ z ∈ v.head?, y.1 ≠ z.1) : IsReduced (u ++ v) :=
    isReduced_append.mpr ⟨hu, hv, fun y hy z hz e => ne y hy z hz (by rw [e]; rfl)⟩
  have head (x : Fin 2) (j : ℤ) (hj : j ≠ 0) (s : List (Fin 2 × Bool)) :
      ∀ z ∈ (block x j ++ s).head?, z.1 = x := fun z hz => by
    rw [List.head?_append_of_ne_nil _ (block_ne_nil hj)] at hz
    exact mem_block (List.mem_of_mem_head? hz)
  have last (x : Fin 2) (j : ℤ) : ∀ y ∈ (block x j).getLast?, y.1 = x := fun y hy =>
    mem_block (List.mem_of_getLast? hy)
  have r₁ : IsReduced (block 1 (m - n) ++ (0, ε) :: r) :=
    join (block_reduced _ _) tail fun y hy z hz => by
      obtain rfl : (0, ε) = z := by simpa using hz
      rw [last _ _ y hy]
      exact one_ne_zero
  have r₂ : IsReduced (block 0 k ++ (block 1 (m - n) ++ (0, ε) :: r)) :=
    join (block_reduced _ _) r₁ fun y hy z hz => by
      rw [last _ _ y hy, head 1 _ (by omega) _ z hz]
      exact zero_ne_one
  have r₃ : IsReduced (block 1 n ++ (block 0 k ++ (block 1 (m - n) ++ (0, ε) :: r))) :=
    join (block_reduced _ _) r₂ fun y hy z hz => by
      rw [last _ _ y hy, head 0 _ hk _ z hz]
      exact one_ne_zero
  have value : c n ^ k * g =
      FreeGroup.mk (block 1 n ++ (block 0 k ++ (block 1 (m - n) ++ (0, ε) :: r))) := by
    rw [← mk_toWord (x := g), h, c_zpow]
    simp only [← mul_mk, mk_block]
    change of 1 ^ n * of 0 ^ k * of 1 ^ (-n) * _ = _
    rw [sub_eq_neg_add, zpow_add]
    simp only [mul_assoc]
  -- the first letter of `a ^ k`
  obtain ⟨y, s, hs⟩ := List.exists_cons_of_ne_nil (block_ne_nil (x := 0) hk)
  have hy : y.1 = 0 := mem_block (hs ▸ List.mem_cons_self)
  refine ⟨y.2, s ++ (block 1 (m - n) ++ (0, ε) :: r), ?_⟩
  rw [value, toWord_mk, r₃.reduce_eq, hs]
  simp [← hy]

/-- The `c_n` play ping-pong, so no non-empty reduced word in them is `e`. -/
theorem lift_injective : Function.Injective (FreeGroup.lift c) := by
  refine injective_lift_of_ping_pong_zpow (α := F) c Xset ⟨0, a, true, [], ?_⟩ ?_ ?_
  · simp [a, block]
  · intro m n hmn
    refine Set.disjoint_left.mpr ?_
    rintro g ⟨ε, r, h⟩ ⟨ε', r', h'⟩
    exact hmn (block_unique (h.symm.trans h'))
  · intro n m hnm k hk
    rintro _ ⟨g, hg, rfl⟩
    exact moves hnm hk hg

/-- Every subfamily of the `c_n` is a free basis of the subgroup that it generates. -/
theorem subfamily (N : Set ℤ) : ∃ β : FreeGroupBasis N (Subgroup.closure (c '' N)),
    ∀ n : N, (β n : F) = c n := by
  let f : FreeGroup N →* F := FreeGroup.lift fun n => c n
  have hf : Function.Injective f := by
    -- a reduced word in the subfamily is a reduced word in all the `c_n`
    have : f = (FreeGroup.lift c).comp (FreeGroup.map Subtype.val) := by
      ext n
      simp [f]
    rw [this]
    exact lift_injective.comp 
      ((FreeUniversal2.MapsBetween.maps_between_free_groups.{0, 0}.2.1 N ℤ Subtype.val
        Subtype.val_injective).1)
  have range : f.range = Subgroup.closure (c '' N) := by
    rw [FreeGroup.range_lift_eq_closure, Set.image_eq_range]
  refine ⟨.ofRepr ((MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr range)).symm, ?_⟩
  intro n
  exact FreeGroup.lift_apply_of

/-- `C`, the subgroup generated by all the `c_n`. -/
def C : Subgroup F := Subgroup.closure (Set.range c)

/-- `C` is normal: conjugation by `a`, `b` and their inverses maps the `c_n` into `C`. -/
theorem C_normal : C.Normal := by
  have gen (n : ℤ) : c n ∈ C := Subgroup.subset_closure ⟨n, rfl⟩
  have ha : a ∈ C := by simpa [c] using gen 0
  -- the elements that conjugate `C` into itself in both directions form a subgroup
  have top : Subgroup.normalizer (C : Set F) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    fin_cases x
    · exact Subgroup.le_normalizer ha
    · have up : ∀ h ∈ C, b * h * b⁻¹ ∈ C := by
        intro h hh
        induction hh using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨n, rfl⟩ := hx
          have e : b * c n * b⁻¹ = c (n + 1) := by simp only [c]; group
          exact e ▸ gen _
        | one => simp
        | mul x y _ _ hx hy => simpa [mul_assoc] using C.mul_mem hx hy
        | inv x _ hx => simpa [mul_assoc] using C.inv_mem hx
      have down : ∀ h ∈ C, b⁻¹ * h * b ∈ C := by
        intro h hh
        induction hh using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨n, rfl⟩ := hx
          have e : b⁻¹ * c n * b = c (n - 1) := by simp only [c]; group
          exact e ▸ gen _
        | one => simp
        | mul x y _ _ hx hy => simpa [mul_assoc] using C.mul_mem hx hy
        | inv x _ hx => simpa [mul_assoc] using C.inv_mem hx
      refine Subgroup.mem_normalizer_iff.mpr fun h => ⟨up h, fun hh => ?_⟩
      have := down _ hh
      change b⁻¹ * (b * h * b⁻¹) * b ∈ C at this
      simpa [mul_assoc] using this
  exact Subgroup.normalizer_eq_top_iff.mp top

/-- The homomorphism `η` to the integers with `a ↦ 0` and `b ↦ 1`. -/
def η : F →* Multiplicative ℤ := FreeGroup.lift ![1, Multiplicative.ofAdd 1]

theorem C_eq_normalClosure : C = Subgroup.normalClosure {a} := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨n, rfl⟩
    have := Subgroup.normalClosure_normal (s := {a}).conj_mem a
      (Subgroup.subset_normalClosure rfl) (b ^ n)
    simpa [c] using this
  · have := C_normal
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    exact Subgroup.subset_closure ⟨0, by simp [c]⟩

theorem C_eq_ker : C = η.ker := by
  have := C_normal
  have ha : a ∈ C := Subgroup.subset_closure ⟨0, by simp [c]⟩
  apply le_antisymm
  · rw [C_eq_normalClosure]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    simp [η, a, MonoidHom.mem_ker]
  · -- modulo `C` every `g` is `b ^ η(g)`
    have key : QuotientGroup.mk' C = (zpowersHom (F ⧸ C) (QuotientGroup.mk' C b)).comp η := by
      ext x
      fin_cases x
      · simpa [η, a] using ha
      · simp [η, b]
    intro g hg
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' C g = 1
    rw [key, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, _root_.map_one]

/-- `grp.free.conjugates-free-of-infinite-rank.proof-ping-pong-on-reduced-words`. In `F(a, b)` put
`c_n = b ^ n a b ^ (-n)` for each integer `n`.
1. The `c_n` are pairwise different and are a free basis of the subgroup `C` that they generate.
2. The same holds for each subfamily. So `F(a, b)` has a free subgroup of rank `k` for each natural
number `k`, and one of countably infinite rank; and free groups of different finite ranks are not
isomorphic.
3. `C` is the normal closure of `a`, and the kernel of the homomorphism to the integers with `a ↦ 0`
and `b ↦ 1`. -/
theorem conjugates :
    (Function.Injective c ∧ ∃ β : FreeGroupBasis ℤ (Subgroup.closure (Set.range c)),
      ∀ n, (β n : F) = b ^ n * a * b ^ (-n)) ∧
    ((∀ N : Set ℤ, ∃ β : FreeGroupBasis N (Subgroup.closure (c '' N)), ∀ n : N, (β n : F) = c n) ∧
      (∀ k : ℕ, ∃ H : Subgroup F, Nonempty (FreeGroupBasis (Fin k) H)) ∧
      (∃ H : Subgroup F, Nonempty (FreeGroupBasis ℕ H)) ∧
      ∀ k l : ℕ, k ≠ l → IsEmpty (FreeGroup (Fin k) ≃* FreeGroup (Fin l))) ∧
    (Subgroup.closure (Set.range c) = Subgroup.normalClosure {a} ∧
      Subgroup.closure (Set.range c) =
        (FreeGroup.lift ![1, Multiplicative.ofAdd 1] : F →* Multiplicative ℤ).ker) := by
  have inj : Function.Injective c := fun m n h =>
    of_injective (lift_injective (by simpa using h))
  refine ⟨⟨inj, ?_⟩, ⟨subfamily, fun k => ?_, ?_, fun k l hkl => ⟨fun e => ?_⟩⟩,
    C_eq_normalClosure, C_eq_ker⟩
  · have range : (FreeGroup.lift c).range = Subgroup.closure (Set.range c) :=
      FreeGroup.range_lift_eq_closure
    refine ⟨.ofRepr ((MonoidHom.ofInjective lift_injective).trans
      (MulEquiv.subgroupCongr range)).symm, fun n => ?_⟩
    exact FreeGroup.lift_apply_of
  · obtain ⟨β, -⟩ := subfamily (Set.range fun i : Fin k => ((i : ℕ) : ℤ) + 1)
    exact ⟨_, ⟨β.reindex (Equiv.ofInjective _ fun i j h => by
      apply Fin.ext; omega).symm⟩⟩
  · obtain ⟨β, -⟩ := subfamily Set.univ
    exact ⟨_, ⟨β.reindex ((Equiv.Set.univ ℤ).trans (Denumerable.eqv ℤ))⟩⟩
  · have maps := FreeUniversal2.MapsBetween.maps_between_free_groups.{0, 0}.2.2.1
    rcases Nat.lt_or_gt_of_ne hkl with h | h
    · exact (maps k l).2.1 h ⟨e.toMonoidHom, e.surjective⟩
    · exact (maps l k).2.1 h ⟨e.symm.toMonoidHom, e.symm.surjective⟩

end Arche.Lessons.GroupProofs.FreeCentralisers1.Conjugates
