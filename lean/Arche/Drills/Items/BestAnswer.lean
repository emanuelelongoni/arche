import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.cosets.normaliser-universal-property.best-answer.yaml`.

`conj g S` is the set `gSg⁻¹`. If `H ≤ K`, then `(H.subgroupOf K).Normal` says that `H` is normal in
`K`, and `C.relIndex M` is the index of `C` in `M`. The points `1, 2, 3, 4` of a permutation are
`0, 1, 2, 3`, and the products `f * g` of permutations are read from right to left. In
`DihedralGroup n`, the `2n` symmetries of a regular polygon with `n` corners, `r i` are the
rotations and `sr i` the reflections.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.BestAnswer

open Subgroup
open Multiplicative (ofAdd)

/-! ### Shared -/

section Shared

variable {G : Type*} [Group G]

/-- The set `gSg⁻¹` of all `gsg⁻¹` with `s` in `S`. -/
def conj (g : G) (S : Set G) : Set G := (fun s => g * s * g⁻¹) '' S

/-- The set `HK` of all products `hk` with `h` in `H` and `k` in `K`. -/
def products (H K : Subgroup G) : Set G := {x | ∃ h ∈ H, ∃ k ∈ K, h * k = x}

/-- `gHg⁻¹ = H` holds exactly when `g` lies in the normaliser of Mathlib. -/
theorem conj_eq_iff (g : G) (H : Subgroup G) :
    conj g H = (H : Set G) ↔ g ∈ normalizer (H : Set G) :=
  mem_normalizer_iff_conj_image_eq.symm

/-- The centraliser of Mathlib consists of the elements that commute with all of `H`. -/
theorem cen (H : Subgroup G) (g : G) :
    g ∈ centralizer (H : Set G) ↔ ∀ h ∈ H, g * h = h * g := by
  rw [mem_centralizer_iff]
  exact forall₂_congr fun _ _ => eq_comm

/-- The elements of `⟨c⟩` are `e, c, …, cⁿ⁻¹` if `cⁿ = e`. -/
theorem mem_powers {c : G} {n : ℕ} (hn : 0 < n) (hc : c ^ n = 1) (x : G) :
    x ∈ zpowers c ↔ ∃ k : Fin n, c ^ (k : ℕ) = x := by
  constructor
  · intro h
    have f : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hc⟩
    obtain ⟨k, rfl⟩ := f.mem_powers_iff_mem_zpowers.2 h
    refine ⟨⟨k % n, Nat.mod_lt _ hn⟩, ?_⟩
    change c ^ (k % n) = c ^ k
    conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hc, one_pow, mul_one]
  · rintro ⟨k, rfl⟩
    exact pow_mem (mem_zpowers c) _

/-- `gSg⁻¹ = S` for a finite set `S`, as a condition that can be tested. -/
theorem conj_finset [DecidableEq G] (g : G) {S : Set G} {T : Finset G} (h : S = T) :
    conj g S = S ↔ T.image (fun s => g * s * g⁻¹) = T := by
  rw [h, conj, ← Finset.coe_image, Finset.coe_inj]

end Shared

/-! ### Permutations of four things -/

/-- The set `{e, (1 2)}`. -/
def swapSet : Finset (Equiv.Perm (Fin 4)) := {1, c[0, 1]}

/-- The set `{e, (1 2)(3 4)}`. -/
def doubleSet : Finset (Equiv.Perm (Fin 4)) := {1, c[0, 1] * c[2, 3]}

/-- The set `{e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}`. -/
def fourSet : Finset (Equiv.Perm (Fin 4)) :=
  {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}

/-- The powers of `(1 2 3 4)`. -/
def turnSet : Finset (Equiv.Perm (Fin 4)) :=
  {1, c[0, 1, 2, 3], c[0, 1, 2, 3] ^ 2, c[0, 1, 2, 3] ^ 3}

/-- Two corners of the square `1, 2, 3, 4` are neighbours. -/
def Neighbours (i j : Fin 4) : Prop := j = i + 1 ∨ i = j + 1

instance (i j : Fin 4) : Decidable (Neighbours i j) := by unfold Neighbours; infer_instance

/-- The three products of two disjoint swaps, with `e`, form a subgroup. -/
def four : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := fourSet
  one_mem' := by decide +kernel
  mul_mem' := by
    intro x y hx hy
    rw [Finset.mem_coe] at *
    revert x y; decide +kernel
  inv_mem' := by
    intro x hx
    change x ∈ (fourSet : Set _) at hx
    change x⁻¹ ∈ (fourSet : Set (Equiv.Perm (Fin 4)))
    rw [Finset.mem_coe] at *
    revert x; decide +kernel

theorem mem_turns (x : Equiv.Perm (Fin 4)) : x ∈ zpowers c[0, 1, 2, 3] ↔ x ∈ turnSet := by
  rw [mem_powers (n := 4) (by norm_num) (by decide +kernel)]
  revert x; decide +kernel

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/normalisers-in-s4`. Among the
`24` permutations of `1, 2, 3, 4`, the numbers of `g` with `gHg⁻¹ = H` are `4`, `8`, `24` and `8`.
The four sets are subgroups. Conjugation by `g` replaces each `i` by `g(i)`. In the first row the
`g` are those that carry `{1, 2}` to itself, and these carry `{3, 4}` to itself; in the second row
those that carry `{1, 2}` to itself or to `{3, 4}`; in the last row those that carry `(1 2 3 4)` to
itself or to its inverse, and these are the `g` that keep neighbours in the square neighbours. In
the third row `H` consists of `e` and all products of two disjoint swaps. -/
theorem normalisers_in_s4 :
    Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
    ((∀ H : Subgroup (Equiv.Perm (Fin 4)), (H : Set (Equiv.Perm (Fin 4))) = {1, c[0, 1]} →
        {g | conj g (H : Set (Equiv.Perm (Fin 4))) = H}.ncard = 4) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)),
        (H : Set (Equiv.Perm (Fin 4))) = {1, c[0, 1] * c[2, 3]} →
        {g | conj g (H : Set (Equiv.Perm (Fin 4))) = H}.ncard = 8) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)), (H : Set (Equiv.Perm (Fin 4))) =
          {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} →
        {g | conj g (H : Set (Equiv.Perm (Fin 4))) = H}.ncard = 24) ∧
      {g | conj g (zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) : Set (Equiv.Perm (Fin 4))) =
        zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 4))}.ncard = 8) ∧
    ((∃ H : Subgroup (Equiv.Perm (Fin 4)), (H : Set (Equiv.Perm (Fin 4))) = {1, c[0, 1]}) ∧
      (∃ H : Subgroup (Equiv.Perm (Fin 4)),
        (H : Set (Equiv.Perm (Fin 4))) = {1, c[0, 1] * c[2, 3]}) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 4)), (H : Set (Equiv.Perm (Fin 4))) =
        {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}) ∧
    (∀ (X : Type*) (g f : Equiv.Perm X) (i : X), (g * f * g⁻¹) (g i) = g (f i)) ∧
    (∀ g : Equiv.Perm (Fin 4),
      (conj g {1, c[0, 1]} = {1, c[0, 1]} ↔ ({0, 1} : Finset (Fin 4)).image g = {0, 1}) ∧
      (({0, 1} : Finset (Fin 4)).image g = {0, 1} → ({2, 3} : Finset (Fin 4)).image g = {2, 3}) ∧
      (conj g {1, c[0, 1] * c[2, 3]} = {1, c[0, 1] * c[2, 3]} ↔
        ({0, 1} : Finset (Fin 4)).image g = {0, 1} ∨
          ({0, 1} : Finset (Fin 4)).image g = {2, 3}) ∧
      (conj g (zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) : Set (Equiv.Perm (Fin 4))) =
          zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) ↔
        g * c[0, 1, 2, 3] * g⁻¹ = c[0, 1, 2, 3] ∨ g * c[0, 1, 2, 3] * g⁻¹ = c[0, 1, 2, 3]⁻¹) ∧
      ((g * c[0, 1, 2, 3] * g⁻¹ = c[0, 1, 2, 3] ∨
          g * c[0, 1, 2, 3] * g⁻¹ = c[0, 1, 2, 3]⁻¹) ↔
        ∀ i j, Neighbours i j → Neighbours (g i) (g j))) ∧
    (∀ x : Equiv.Perm (Fin 4),
      x ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} :
        Set (Equiv.Perm (Fin 4))) ↔
      x = 1 ∨ ∃ i j k l : Fin 4, [i, j, k, l].Nodup ∧ x = Equiv.swap i j * Equiv.swap k l) := by
  have e1 : ({1, c[0, 1]} : Set (Equiv.Perm (Fin 4))) = swapSet := by simp [swapSet]
  have e2 : ({1, c[0, 1] * c[2, 3]} : Set (Equiv.Perm (Fin 4))) = doubleSet := by simp [doubleSet]
  have e3 : ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} :
      Set (Equiv.Perm (Fin 4))) = fourSet := by simp [fourSet]
  have e4 : (zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) : Set (Equiv.Perm (Fin 4))) = turnSet :=
    Set.ext fun x => mem_turns x
  have count : ∀ (S : Set (Equiv.Perm (Fin 4))) (T : Finset (Equiv.Perm (Fin 4))) (n : ℕ),
      S = T → (Finset.univ.filter fun g : Equiv.Perm (Fin 4) =>
        T.image (fun s => g * s * g⁻¹) = T).card = n → {g | conj g S = S}.ncard = n := by
    intro S T n h hn
    rw [← hn, ← Set.ncard_coe_finset]
    congr 1
    ext g
    simpa using conj_finset g h
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide +kernel,
    ⟨fun H h => count _ _ _ (h.trans e1) (by decide +kernel),
      fun H h => count _ _ _ (h.trans e2) (by decide +kernel),
      fun H h => count _ _ _ (h.trans e3) (by decide +kernel),
      count (zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) : Set (Equiv.Perm (Fin 4))) _ _ e4
        (by decide +kernel)⟩,
    ⟨⟨zpowers c[0, 1], ?_⟩, ⟨zpowers (c[0, 1] * c[2, 3]), ?_⟩, four, e3.symm⟩,
    fun X g f i => by simp, fun g => ⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ?_⟩
  · rw [e1]
    ext x
    rw [SetLike.mem_coe, mem_powers (n := 2) (by norm_num) (by decide +kernel), Finset.mem_coe]
    revert x; decide +kernel
  · rw [e2]
    ext x
    rw [SetLike.mem_coe, mem_powers (n := 2) (by norm_num) (by decide +kernel), Finset.mem_coe]
    revert x; decide +kernel
  · rw [conj_finset g e1]; revert g; decide +kernel
  · revert g; decide +kernel
  · rw [conj_finset g e2]; revert g; decide +kernel
  · rw [conj_finset g e4]; revert g; decide +kernel
  · revert g; decide +kernel
  · rw [e3, Finset.mem_coe]; revert x; decide +kernel

/-! ### Where is `H` normal? -/

/-- `e, (1 2)` as a subgroup of the permutations of three things. -/
theorem mem_swap (x : Equiv.Perm (Fin 3)) :
    x ∈ zpowers (c[0, 1] : Equiv.Perm (Fin 3)) ↔ x ∈ ({1, c[0, 1]} : Finset _) := by
  rw [mem_powers (n := 2) (by norm_num) (by decide +kernel)]
  revert x; decide +kernel

/-- `e, (1 2 3), (1 3 2)` as a subgroup of the permutations of three things. -/
theorem mem_cycle (x : Equiv.Perm (Fin 3)) :
    x ∈ zpowers (c[0, 1, 2] : Equiv.Perm (Fin 3)) ↔
      x ∈ ({1, c[0, 1, 2], c[0, 2, 1]} : Finset _) := by
  rw [mem_powers (n := 3) (by norm_num) (by decide +kernel)]
  revert x; decide +kernel

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/where-h-is-normal`. In every
group the set of all `g` with `gHg⁻¹ = H` is a subgroup `M`; `H` lies in it and is normal in it, and
`M` contains every subgroup `K` in which `H` is normal. If `H` is normal in `K` and in `L`, it is
normal in the subgroup generated by them, which lies in `M`. In every group with more than one
element `H = K = {e}` gives `M = G`, which does not lie in `K`. For `H = K = {e, (1 2)}` among the
permutations of three things, `M = H`, and this is not normal. -/
theorem where_h_is_normal :
    (∀ (G : Type*) [Group G] (H : Subgroup G), ∃ M : Subgroup G,
      (M : Set G) = {g | conj g (H : Set G) = H} ∧ H ≤ M ∧ (H.subgroupOf M).Normal ∧
      (∀ K : Subgroup G, H ≤ K → (H.subgroupOf K).Normal → K ≤ M) ∧
      ∀ K L : Subgroup G, H ≤ K → (H.subgroupOf K).Normal → H ≤ L → (H.subgroupOf L).Normal →
        H ≤ K ⊔ L ∧ (H.subgroupOf (K ⊔ L)).Normal ∧ K ⊔ L ≤ M) ∧
    (∀ (G : Type*) [Group G] [Nontrivial G],
      (((⊥ : Subgroup G).subgroupOf ⊥).Normal ∧
        {g : G | conj g ((⊥ : Subgroup G) : Set G) = (⊥ : Subgroup G)} = Set.univ) ∧
      ¬ {g : G | conj g ((⊥ : Subgroup G) : Set G) = (⊥ : Subgroup G)} ⊆ (⊥ : Subgroup G)) ∧
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1]} ∧
      (H.subgroupOf H).Normal ∧ {g | conj g (H : Set _) = H} = (H : Set (Equiv.Perm (Fin 3))) ∧
      ¬ H.Normal) := by
  refine ⟨fun G _ H => ⟨normalizer (H : Set G), ?_, le_normalizer, inferInstance, ?_, ?_⟩,
    fun G _ _ => ?_, zpowers c[0, 1], ?_, ?_, ?_, ?_⟩
  · ext g; exact (conj_eq_iff g H).symm
  · intro K h n
    exact (normal_subgroupOf_iff_le_normalizer h).1 n
  · intro K L hK nK hL nL
    have le : K ⊔ L ≤ normalizer (H : Set G) :=
      sup_le ((normal_subgroupOf_iff_le_normalizer hK).1 nK)
        ((normal_subgroupOf_iff_le_normalizer hL).1 nL)
    have h : H ≤ K ⊔ L := hK.trans le_sup_left
    exact ⟨h, (normal_subgroupOf_iff_le_normalizer h).2 le, le⟩
  · have all : {g : G | conj g ((⊥ : Subgroup G) : Set G) = (⊥ : Subgroup G)} = Set.univ := by
      ext g; simp [conj]
    refine ⟨⟨inferInstance, all⟩, fun h => ?_⟩
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact hx (mem_bot.1 (h (all ▸ Set.mem_univ x)))
  · ext x; rw [SetLike.mem_coe, mem_swap]; simp
  · rw [subgroupOf_self]; infer_instance
  · ext g
    have e : (zpowers (c[0, 1] : Equiv.Perm (Fin 3)) : Set _) =
      (({1, c[0, 1]} : Finset (Equiv.Perm (Fin 3))) : Set _) := Set.ext fun x => mem_swap x
    rw [Set.mem_ofPred_eq, conj_finset g e, SetLike.mem_coe, mem_swap]
    revert g; decide +kernel
  · intro n
    have := n.conj_mem c[0, 1] (mem_zpowers _) c[0, 2]
    rw [mem_swap] at this
    revert this; decide +kernel

/-! ### Five elements -/

section Five

variable {G : Type*} [Group G]

/-- If `H` has five elements, it consists of the powers of some `c`. Each `g` in `M` carries `c` to
`c^f(g)`, where `f` is a homomorphism from `M` to the multipliers modulo `5` with the kernel `C`. -/
theorem multipliers (H M C : Subgroup G) (h5 : Nat.card H = 5)
    (hM : ∀ g, g ∈ M ↔ conj g (H : Set G) = H) (hC : ∀ g, g ∈ C ↔ ∀ h ∈ H, g * h = h * g) :
    C ≤ M ∧ ∃ c, H = zpowers c ∧ orderOf c = 5 ∧ ∃ f : M →* (ZMod 5)ˣ,
      (∀ g : M, (g : G) * c * (g : G)⁻¹ = c ^ (f g : ZMod 5).val) ∧ f.ker = C.subgroupOf M := by
  have le : C ≤ M := by
    intro g hg
    rw [hM]
    have : ∀ h ∈ H, g * h * g⁻¹ = h := fun h hh => by rw [(hC g).1 hg h hh, mul_inv_cancel_right]
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      change g * h * g⁻¹ ∈ (H : Set G)
      rw [this h hh]; exact hh
    · intro hx
      exact ⟨x, hx, this x hx⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have := isCyclic_of_prime_card h5
  obtain ⟨c, hc⟩ := (H.isCyclic_iff_exists_zpowers_eq).1 this
  have o : orderOf c = 5 := by rw [← Nat.card_zpowers, hc, h5]
  have pw : ∀ a b : ℕ, c ^ a = c ^ b ↔ (a : ZMod 5) = b := by
    intro a b
    rw [pow_eq_pow_iff_modEq, o, ZMod.natCast_eq_natCast_iff]
  have ex : ∀ g : M, ∃ a : ZMod 5, (g : G) * c * (g : G)⁻¹ = c ^ a.val := by
    intro g
    have m : (g : G) * c * (g : G)⁻¹ ∈ zpowers c := by
      have h := (hM g).1 g.2
      rw [hc, ← SetLike.mem_coe, ← h]
      exact ⟨c, hc ▸ mem_zpowers c, rfl⟩
    obtain ⟨k, hk⟩ := (mem_powers (n := 5) (by norm_num) (o ▸ pow_orderOf_eq_one c) _).1 m
    refine ⟨((k : ℕ) : ZMod 5), ?_⟩
    rw [← hk, pw, ZMod.natCast_zmod_val]
  choose a ha using ex
  let f : M →* ZMod 5 :=
    { toFun := a
      map_one' := by
        have h := ha 1
        have h' : c ^ 1 = c ^ (a 1).val := by simpa using h
        rw [pw, ZMod.natCast_zmod_val] at h'
        simpa using h'.symm
      map_mul' := by
        intro x y
        have h : c ^ (a (x * y)).val = c ^ ((a x).val * (a y).val) := by
          rw [← ha, pow_mul, ← ha x, conj_pow, ← ha y]
          simp [mul_assoc]
        rw [pw, Nat.cast_mul] at h
        simpa only [ZMod.natCast_zmod_val] using h }
  refine ⟨le, c, hc.symm, o, f.toHomUnits, fun g => ha g, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, mem_subgroupOf, hC, Units.ext_iff]
  change a g = 1 ↔ _
  have key : a g = 1 ↔ (g : G) * c = c * g := by
    rw [← mul_inv_eq_iff_eq_mul, ha g]
    conv_rhs => rw [← pow_one c, ← pow_mul, one_mul, pw, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [key]
  constructor
  · intro h x hx
    rw [← hc] at hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    exact (Commute.zpow_right (show Commute (g : G) c from h) k)
  · exact fun h => h c (hc ▸ mem_zpowers c)

/-- The index of `C` in `M` divides `4`. -/
theorem index_dvd_four (H M C : Subgroup G) (h5 : Nat.card H = 5)
    (hM : ∀ g, g ∈ M ↔ conj g (H : Set G) = H) (hC : ∀ g, g ∈ C ↔ ∀ h ∈ H, g * h = h * g) :
    C.relIndex M ∣ 4 := by
  obtain ⟨-, c, -, -, f, -, hf⟩ := multipliers H M C h5 hM hC
  rw [relIndex, ← hf, index_ker]
  have := card_subgroup_dvd_card f.range
  rwa [show Nat.card (ZMod 5)ˣ = 4 by rw [Nat.card_eq_fintype_card]; decide +kernel] at this

end Five

/-- The map `x ↦ x + b` of the residues modulo `5`. -/
def shift (b : ZMod 5) : Equiv.Perm (ZMod 5) := Equiv.addRight b

/-- The group of the maps `x ↦ ax + b` of the residues modulo `5`, with `a ≠ 0`. -/
def affine : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {f | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, f x = a * x + b}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨a', b', ha', hg⟩
    refine ⟨a * a', a * b' + b, ?_, fun x => ?_⟩
    · clear hf hg; revert a a'; decide
    · rw [Equiv.Perm.mul_apply, hg, hf]; ring
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    have h : ∃ a' : ZMod 5, a' ≠ 0 ∧ a * a' = 1 := by clear hf; revert a; decide
    obtain ⟨a', ha', h⟩ := h
    refine ⟨a', -(a' * b), ha', fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    linear_combination (b - x) * h

/-- The shifts `x ↦ x + b`, a subgroup of `affine`. -/
def shifts : Subgroup affine where
  carrier := {f | ∃ b : ZMod 5, ∀ x, (f : Equiv.Perm (ZMod 5)) x = x + b}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨b, hf⟩ ⟨b', hg⟩
    refine ⟨b' + b, fun x => ?_⟩
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg, hf]; ring
  inv_mem' := by
    rintro f ⟨b, hf⟩
    refine ⟨-b, fun x => ?_⟩
    rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, hf]; ring

theorem card_shifts : Nat.card shifts = 5 := by
  have h : ∀ b, shift b ∈ affine := fun b => ⟨1, b, by decide, fun x => by simp [shift]⟩
  let φ : ZMod 5 → shifts := fun b => ⟨⟨shift b, h b⟩, b, fun x => rfl⟩
  have : Function.Bijective φ := by
    constructor
    · intro b b' e
      have := congrArg (fun f : shifts => ((f : affine) : Equiv.Perm (ZMod 5)) 0) e
      simpa [φ, shift] using this
    · rintro ⟨⟨f, hf⟩, b, hb⟩
      exact ⟨b, Subtype.ext (Subtype.ext (Equiv.ext fun x => (hb x).symm))⟩
  rw [← Nat.card_eq_of_bijective φ this, Nat.card_zmod]

/-- Conjugation by `x ↦ ax + b` carries the shift by `t` to the shift by `at`. -/
theorem conj_shift (g s : affine) (a b t : ZMod 5)
    (hg : ∀ x, (g : Equiv.Perm (ZMod 5)) x = a * x + b)
    (hs : ∀ x, (s : Equiv.Perm (ZMod 5)) x = x + t) (x : ZMod 5) :
    ((g * s * g⁻¹ : affine) : Equiv.Perm (ZMod 5)) x = x + a * t := by
  obtain ⟨y, rfl⟩ := (g : Equiv.Perm (ZMod 5)).surjective x
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  rw [show (g : Equiv.Perm (ZMod 5))⁻¹ ((g : Equiv.Perm (ZMod 5)) y) = y from
    (g : Equiv.Perm (ZMod 5)).symm_apply_apply y, hs, hg, hg]; ring

instance shifts_normal : shifts.Normal := by
  refine ⟨?_⟩
  rintro s ⟨t, hs⟩ g
  obtain ⟨a, b, -, hg⟩ := g.2
  exact ⟨a * t, conj_shift g s a b t hg hs⟩

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/five-elements`. If `H` has five
elements, `M` consists of the `g` with `gHg⁻¹ = H` and `C` of the `g` that commute with all of `H`,
then the index of `C` in `M` is `1`, `2` or `4`, so never `3` or `5`. For `H` consists of the powers
of an element `c`, each `g` in `M` carries `c` to `c^f(g)` with `f(g)` one of `1, 2, 3, 4`, and `f`
is a homomorphism to the multipliers modulo `5` with the kernel `C`. In every abelian group the
index is `1`, and the residues modulo `5` are an example. For the rotations of the regular pentagon
`M` is the whole group, `C` consists of the rotations, the index is `2`, and each reflection carries
each rotation to its inverse. For the shifts among the maps `x ↦ ax + b` of the residues modulo `5`,
`M` is the whole group, the index is `4`, and for every `a ≠ 0` the maps `x ↦ ax + b` carry the
shift by `t` to the shift by `at`. -/
theorem five_elements :
    (∀ (G : Type*) [Group G] (H M C : Subgroup G), Nat.card H = 5 →
      (∀ g, g ∈ M ↔ conj g (H : Set G) = H) → (∀ g, g ∈ C ↔ ∀ h ∈ H, g * h = h * g) →
      (C.relIndex M = 1 ∨ C.relIndex M = 2 ∨ C.relIndex M = 4) ∧
      C.relIndex M ≠ 3 ∧ C.relIndex M ≠ 5 ∧ C.relIndex M ∣ 4 ∧
      C ≤ M ∧ ∃ c, H = zpowers c ∧ orderOf c = 5 ∧ ∃ f : M →* (ZMod 5)ˣ,
        (∀ g : M, (g : G) * c * (g : G)⁻¹ = c ^ (f g : ZMod 5).val) ∧
          f.ker = C.subgroupOf M) ∧
    ((∀ (G : Type*) [CommGroup G] (H M C : Subgroup G),
        (∀ g, g ∈ M ↔ conj g (H : Set G) = H) → (∀ g, g ∈ C ↔ ∀ h ∈ H, g * h = h * g) →
        C.relIndex M = 1) ∧
      Nat.card (⊤ : Subgroup (Multiplicative (ZMod 5))) = 5) ∧
    (∃ H M C : Subgroup (DihedralGroup 5), (H : Set (DihedralGroup 5)) = Set.range DihedralGroup.r ∧
      Nat.card H = 5 ∧ (∀ g, g ∈ M ↔ conj g (H : Set (DihedralGroup 5)) = H) ∧
      (∀ g, g ∈ C ↔ ∀ h ∈ H, g * h = h * g) ∧ M = ⊤ ∧ C = H ∧ C.relIndex M = 2 ∧
      ∀ i, ∀ h ∈ H, DihedralGroup.sr i * h * (DihedralGroup.sr i)⁻¹ = h⁻¹) ∧
    (Nat.card shifts = 5 ∧ (∃ M C : Subgroup affine,
      (∀ g, g ∈ M ↔ conj g (shifts : Set _) = shifts) ∧
      (∀ g, g ∈ C ↔ ∀ h ∈ shifts, g * h = h * g) ∧ M = ⊤ ∧ C.relIndex M = 4) ∧
      (∀ a : ZMod 5, a ≠ 0 → ∃ g : affine, ∀ x, (g : Equiv.Perm (ZMod 5)) x = a * x) ∧
      ∀ (g s : affine) (a b t : ZMod 5), (∀ x, (g : Equiv.Perm (ZMod 5)) x = a * x + b) →
        (∀ x, (s : Equiv.Perm (ZMod 5)) x = x + t) →
        ∀ x, ((g * s * g⁻¹ : affine) : Equiv.Perm (ZMod 5)) x = x + a * t) := by
  have four : ∀ n : ℕ, n ∣ 4 → n = 1 ∨ n = 2 ∨ n = 4 := by
    intro n h
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases n <;> simp_all
  have mul2 : ∀ a : ZMod 5, a ≠ 0 → ∃ g : affine, ∀ x, (g : Equiv.Perm (ZMod 5)) x = a * x := by
    intro a ha
    have h : ∃ a' : ZMod 5, a * a' = 1 := by revert a; decide
    obtain ⟨a', h⟩ := h
    exact ⟨⟨⟨fun x => a * x, fun x => a' * x, fun x => by linear_combination x * h,
      fun x => by linear_combination x * h⟩, a, 0, ha, fun x => (add_zero _).symm⟩, fun x => rfl⟩
  refine ⟨fun G _ H M C h5 hM hC => ?_, ⟨fun G _ H M C hM hC => ?_, by simp⟩, ?_, card_shifts,
    ⟨normalizer (shifts : Set affine), centralizer (shifts : Set affine),
      fun g => (conj_eq_iff g _).symm, cen _, normalizer_eq_top _, ?_⟩, mul2, conj_shift⟩
  · have d := index_dvd_four H M C h5 hM hC
    exact ⟨four _ d, fun h => by rw [h] at d; omega, fun h => by rw [h] at d; omega, d,
      multipliers H M C h5 hM hC⟩
  · have : C = ⊤ := eq_top_iff.2 fun g _ => (hC g).2 fun h _ => mul_comm g h
    rw [this, relIndex_top_left]
  · let H : Subgroup (DihedralGroup 5) := zpowers (DihedralGroup.r 1)
    have mem : ∀ g, g ∈ H ↔ ∃ i, DihedralGroup.r i = g := by
      intro g
      rw [mem_powers (n := 5) (by norm_num) (by decide +kernel)]
      revert g; decide +kernel
    have hn : H.Normal := by
      refine ⟨fun n hn g => ?_⟩
      rw [mem] at *
      obtain ⟨i, rfl⟩ := hn
      revert i g; decide +kernel
    have hc : centralizer (H : Set (DihedralGroup 5)) = H := by
      ext g
      rw [cen, mem]
      constructor
      · intro h
        have := h (DihedralGroup.r 1) (mem_zpowers _)
        clear h; revert g; decide +kernel
      · rintro ⟨i, rfl⟩ h hh
        obtain ⟨j, rfl⟩ := (mem h).1 hh
        rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
    refine ⟨H, normalizer (H : Set (DihedralGroup 5)), centralizer (H : Set (DihedralGroup 5)),
      Set.ext mem, ?_,
      fun g => (conj_eq_iff g _).symm, cen _, normalizer_eq_top _, hc, ?_, fun i h hh => ?_⟩
    · rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
    · rw [normalizer_eq_top, relIndex_top_right, hc, index_eq_two_iff]
      refine ⟨DihedralGroup.sr 0, fun b => ?_⟩
      rw [mem, mem]
      revert b; decide +kernel
    · obtain ⟨j, rfl⟩ := (mem h).1 hh
      clear hh; revert i j; decide +kernel
  · obtain ⟨g, hg⟩ := mul2 2 (by decide)
    have one : (⟨shift 1, 1, 1, by decide, fun x => by simp [shift]⟩ : affine) ∈ shifts :=
      ⟨1, fun x => rfl⟩
    have sq : g ^ 2 ∉ centralizer (shifts : Set affine) := by
      intro h
      have := congrArg (fun f : affine => (f : Equiv.Perm (ZMod 5)) 0) ((cen _ _).1 h _ one)
      simp [pow_two, hg, shift] at this
      revert this; decide
    have d := index_dvd_four shifts _ _ card_shifts (fun g => (conj_eq_iff g _).symm) (cen shifts)
    rw [normalizer_eq_top, relIndex_top_right] at *
    rcases four _ d with h | h | h
    · rw [index_eq_one] at h
      exact absurd (h ▸ mem_top _) sq
    · exact absurd (sq_mem_of_index_two h g) sq
    · exact h

/-! ### Products -/

/-- If `kHk⁻¹ = H` for all `k` in `K`, then `khk⁻¹` and `k⁻¹hk` lie in `H`. -/
theorem conj_mem_both {G : Type*} [Group G] (H K : Subgroup G)
    (hK : ∀ k ∈ K, conj k (H : Set G) = H) :
    ∀ h ∈ H, ∀ k ∈ K, k * h * k⁻¹ ∈ H ∧ k⁻¹ * h * k ∈ H := by
  intro h hh k hk
  have a : ∀ k ∈ K, k * h * k⁻¹ ∈ H := fun k hk => by
    have : k * h * k⁻¹ ∈ conj k (H : Set G) := ⟨h, hh, rfl⟩
    rwa [hK k hk] at this
  exact ⟨a k hk, by simpa using a k⁻¹ (K.inv_mem hk)⟩

/-- If `kHk⁻¹ = H` for all `k` in `K`, then `HK` is a subgroup, and `H` is normal in it. -/
theorem products_subgroup {G : Type*} [Group G] (H K : Subgroup G)
    (hK : ∀ k ∈ K, conj k (H : Set G) = H) :
    ∃ P : Subgroup G, (P : Set G) = products H K ∧ H ≤ P ∧ K ≤ P ∧ (H.subgroupOf P).Normal := by
  have m := conj_mem_both H K hK
  let P : Subgroup G :=
    { carrier := products H K
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨h, hh, k, hk, rfl⟩ ⟨h', hh', k', hk', rfl⟩
        exact ⟨h * (k * h' * k⁻¹), H.mul_mem hh (m h' hh' k hk).1, k * k', K.mul_mem hk hk',
          by group⟩
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        exact ⟨k⁻¹ * h⁻¹ * k, (m _ (H.inv_mem hh) k hk).2, k⁻¹, K.inv_mem hk, by group⟩ }
  have l : H ≤ P := fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩
  refine ⟨P, rfl, l, fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩,
    (normal_subgroupOf_iff_le_normalizer l).2 ?_⟩
  rintro _ ⟨h, hh, k, hk, rfl⟩
  exact mul_mem (le_normalizer hh) ((conj_eq_iff k H).1 (hK k hk))

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/one-normalises-the-other`. If
`kHk⁻¹ = H` for every `k` in `K`, then in every group the set `HK` is a subgroup, `H` is normal in
it, and `HK = KH`; the equations of the explanation hold too. For `H = {e, (1 2 3), (1 3 2)}` and
`K = {e, (1 2)}` the condition holds, but `K` is not normal in `HK`, and `(1 2)` and `(1 2 3)` do
not commute. -/
theorem one_normalises_the_other :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), (∀ k ∈ K, conj k (H : Set G) = H) →
      (∃ P : Subgroup G, (P : Set G) = products H K ∧ H ≤ P ∧ (H.subgroupOf P).Normal) ∧
      products H K = products K H ∧
      ∀ h ∈ H, ∀ k ∈ K, k * h * k⁻¹ ∈ H ∧ k⁻¹ * h * k ∈ H) ∧
    (∀ (G : Type*) [Group G] (h k h' k' : G),
      h * k * (h' * k') = h * (k * h' * k⁻¹) * (k * k') ∧ h * k = k * (k⁻¹ * h * k)) ∧
    (∃ H K P : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]} ∧
      (K : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1]} ∧
      (∀ k ∈ K, conj k (H : Set _) = H) ∧ (P : Set (Equiv.Perm (Fin 3))) = products H K ∧
      K ≤ P ∧ ¬ (K.subgroupOf P).Normal ∧
      (c[0, 1, 2] ∈ H ∧ c[0, 1] ∈ K ∧
        (c[0, 1, 2] * c[0, 1] : Equiv.Perm (Fin 3)) ≠ c[0, 1] * c[0, 1, 2])) := by
  refine ⟨fun G _ H K hK => ⟨?_, ?_, conj_mem_both H K hK⟩,
    fun G _ h k h' k' => ⟨by group, by group⟩, ?_⟩
  · obtain ⟨P, a, b, -, d⟩ := products_subgroup H K hK
    exact ⟨P, a, b, d⟩
  · ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨k, hk, k⁻¹ * h * k, (conj_mem_both H K hK h hh k hk).2, by group⟩
    · rintro ⟨k, hk, h, hh, rfl⟩
      exact ⟨k * h * k⁻¹, (conj_mem_both H K hK h hh k hk).1, k, hk, by group⟩
  · have e : (zpowers (c[0, 1, 2] : Equiv.Perm (Fin 3)) : Set _) =
      (({1, c[0, 1, 2], c[0, 2, 1]} : Finset (Equiv.Perm (Fin 3))) : Set _) :=
        Set.ext fun x => mem_cycle x
    have hK : ∀ k ∈ zpowers (c[0, 1] : Equiv.Perm (Fin 3)),
        conj k (zpowers (c[0, 1, 2] : Equiv.Perm (Fin 3)) : Set _) =
          zpowers (c[0, 1, 2] : Equiv.Perm (Fin 3)) := by
      intro k _
      rw [conj_finset k e]
      clear * -
      revert k; decide +kernel
    obtain ⟨P, a, b, d, -⟩ := products_subgroup _ _ hK
    refine ⟨zpowers c[0, 1, 2], zpowers c[0, 1], P, by rw [e]; simp, ?_, hK, a, d, fun n => ?_,
      mem_zpowers _, mem_zpowers _, by decide +kernel⟩
    · ext x; rw [SetLike.mem_coe, mem_swap]; simp
    · have := (normal_subgroupOf_iff d).1 n c[0, 1] c[0, 1, 2] (mem_zpowers _) (b (mem_zpowers _))
      rw [mem_swap] at this
      revert this; decide +kernel

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/orders-four-and-nine`. If `N`
and `M` are normal subgroups with `4` and `9` elements of any group, then `N ∩ M = {e}`, `nm = mn`,
and there are `36` products `nm`, one for each pair. The residues modulo `36` contain such
subgroups, and there no element of order `4` has the square `e`. The pairs of a residue modulo `36`
and a permutation of three things form a group with such subgroups that is not abelian. -/
theorem orders_four_and_nine :
    (∀ (G : Type*) [Group G] (N M : Subgroup G), N.Normal → M.Normal → Nat.card N = 4 →
      Nat.card M = 9 → N ⊓ M = ⊥ ∧ (∀ n ∈ N, ∀ m ∈ M, n * m = m * n) ∧
        (products N M).ncard = 36 ∧
        ∀ n ∈ N, ∀ m ∈ M, ∀ n₁ ∈ N, ∀ m₁ ∈ M, n * m = n₁ * m₁ → n = n₁ ∧ m = m₁) ∧
    (∃ N M : Subgroup (Multiplicative (ZMod 36)), N.Normal ∧ M.Normal ∧ Nat.card N = 4 ∧
      Nat.card M = 9 ∧ ∃ n ∈ N, orderOf n = 4 ∧ n ^ 2 ≠ 1) ∧
    (∃ N M : Subgroup (Multiplicative (ZMod 36) × Equiv.Perm (Fin 3)), N.Normal ∧ M.Normal ∧
      Nat.card N = 4 ∧ Nat.card M = 9 ∧
      ∃ x y : Multiplicative (ZMod 36) × Equiv.Perm (Fin 3), x * y ≠ y * x) := by
  have o4 : ∀ {G : Type} [Group G] (x : G), ¬ x ^ 2 = 1 → x ^ 4 = 1 → orderOf x = 4 :=
    fun x h h' => by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      simpa using orderOf_eq_prime_pow (p := 2) (n := 1) (x := x) (by simpa using h)
        (by simpa using h')
  have o9 : ∀ {G : Type} [Group G] (x : G), ¬ x ^ 3 = 1 → x ^ 9 = 1 → orderOf x = 9 :=
    fun x h h' => by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      simpa using orderOf_eq_prime_pow (p := 3) (n := 1) (x := x) (by simpa using h)
        (by simpa using h')
  refine ⟨fun G _ N M nN nM h4 h9 => ?_,
    ⟨zpowers (ofAdd 9), zpowers (ofAdd 4), inferInstance, inferInstance, ?_, ?_, ofAdd 9,
      mem_zpowers _, o4 _ (by decide) (by decide), by decide⟩,
    ⟨zpowers (ofAdd 9, 1), zpowers (ofAdd 4, 1), ?_, ?_, ?_, ?_, (1, c[0, 1]), (1, c[0, 2]), ?_⟩⟩
  · have d : N ⊓ M = ⊥ := disjoint_iff.1 (disjoint_of_coprime_natCard (by rw [h4, h9]; norm_num))
    have inj : ∀ n ∈ N, ∀ m ∈ M, ∀ n₁ ∈ N, ∀ m₁ ∈ M, n * m = n₁ * m₁ → n = n₁ ∧ m = m₁ := by
      intro n hn m hm n₁ hn₁ m₁ hm₁ h
      have e : n₁⁻¹ * n = m₁ * m⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
      have : n₁⁻¹ * n ∈ N ⊓ M :=
        ⟨N.mul_mem (N.inv_mem hn₁) hn, e ▸ M.mul_mem hm₁ (M.inv_mem hm)⟩
      rw [d, mem_bot, inv_mul_eq_one] at this
      subst this
      exact ⟨rfl, mul_left_cancel h⟩
    refine ⟨d, fun n hn m hm => ?_, ?_, inj⟩
    · exact commute_of_normal_of_disjoint N M nN nM (disjoint_iff.2 d) n m hn hm
    · have e : products N M = Set.range fun p : N × M => (p.1 : G) * p.2 := by
        ext x
        constructor
        · rintro ⟨n, hn, m, hm, rfl⟩; exact ⟨(⟨n, hn⟩, ⟨m, hm⟩), rfl⟩
        · rintro ⟨⟨n, m⟩, rfl⟩; exact ⟨n, n.2, m, m.2, rfl⟩
      have i : Function.Injective fun p : N × M => (p.1 : G) * p.2 := by
        rintro ⟨n, m⟩ ⟨n₁, m₁⟩ h
        obtain ⟨a, b⟩ := inj n n.2 m m.2 n₁ n₁.2 m₁ m₁.2 h
        exact Prod.ext (Subtype.ext a) (Subtype.ext b)
      rw [e, ← Nat.card_coe_set_eq, Nat.card_range_of_injective i, Nat.card_prod, h4, h9]
  · rw [Nat.card_zpowers]; exact o4 _ (by decide) (by decide)
  · rw [Nat.card_zpowers]; exact o9 _ (by decide) (by decide)
  · refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    refine mem_zpowers_iff.2 ⟨k, ?_⟩
    ext1 <;> simp
  · refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    refine mem_zpowers_iff.2 ⟨k, ?_⟩
    ext1 <;> simp
  · rw [Nat.card_zpowers]; exact o4 _ (by decide) (by decide)
  · rw [Nat.card_zpowers]; exact o9 _ (by decide) (by decide)
  · intro h
    have := congrArg Prod.snd h
    revert this; decide +kernel

/-! ### Who commutes with it? -/

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/commuting-with-one-symmetry`. In
the group of the symmetries of the regular hexagon `6` elements commute with `r` and `12` with `r³`,
and `4` commute with each reflection `s`, namely `e`, `r³`, `s` and `r³s`. In the group of the
regular pentagon `2` commute with each reflection `s`, namely `e` and `s`. The groups have `2n`
elements, `sr = r⁻¹s`, `r ≠ r⁻¹`, exactly the rotations commute with `r`, and `r³` is its own
inverse. In every group with `sr = r⁻¹s`, the power `rᵏ` commutes with `s` exactly when
`rᵏ = r⁻ᵏ`, and `rᵏs` commutes with `s` exactly when `rᵏ` does. -/
theorem commuting_with_one_symmetry :
    ({g : DihedralGroup 6 | g * .r 1 = .r 1 * g}.ncard = 6 ∧
      {g : DihedralGroup 6 | g * .r 1 ^ 3 = .r 1 ^ 3 * g}.ncard = 12 ∧
      (∀ i, {g : DihedralGroup 6 | g * .sr i = .sr i * g}.ncard = 4) ∧
      ∀ i, {g : DihedralGroup 5 | g * .sr i = .sr i * g}.ncard = 2) ∧
    (Nat.card (DihedralGroup 6) = 2 * 6 ∧ Nat.card (DihedralGroup 5) = 2 * 5 ∧
      (∀ i, (.sr i * .r 1 : DihedralGroup 6) = (.r 1)⁻¹ * .sr i) ∧
      (∀ i, (.sr i * .r 1 : DihedralGroup 5) = (.r 1)⁻¹ * .sr i) ∧
      (.r 1 : DihedralGroup 6) ≠ (.r 1)⁻¹ ∧ ((.r 1 : DihedralGroup 6) ^ 3)⁻¹ = .r 1 ^ 3) ∧
    ({g : DihedralGroup 6 | g * .r 1 = .r 1 * g} = Set.range .r ∧
      (∀ i, {g : DihedralGroup 6 | g * .sr i = .sr i * g} =
        {1, .r 1 ^ 3, .sr i, .r 1 ^ 3 * .sr i}) ∧
      ∀ i, {g : DihedralGroup 5 | g * .sr i = .sr i * g} = {1, .sr i}) ∧
    (∀ (G : Type*) [Group G] (r s : G), s * r = r⁻¹ * s → ∀ k : ℤ,
      (r ^ k * s = s * r ^ k ↔ r ^ k = r ^ (-k)) ∧
      (r ^ k * s * s = s * (r ^ k * s) ↔ r ^ k * s = s * r ^ k)) := by
  refine ⟨⟨?_, ?_, fun i => ?_, fun i => ?_⟩,
    ⟨by rw [DihedralGroup.nat_card], by rw [DihedralGroup.nat_card], by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨?_, fun i => ?_, fun i => ?_⟩,
    fun G _ r s h k => ⟨?_, ?_⟩⟩
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel
  · rw [Set.ncard_eq_toFinset_card']; decide +kernel
  · rw [Set.ncard_eq_toFinset_card']; revert i; decide +kernel
  · rw [Set.ncard_eq_toFinset_card']; revert i; decide +kernel
  · ext g
    rw [Set.mem_ofPred_eq, Set.mem_range]
    revert g; decide +kernel
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert i g; decide +kernel
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert i g; decide +kernel
  · have c : s * r * s⁻¹ = r⁻¹ := by rw [h, mul_inv_cancel_right]
    have e : s * r ^ k = r ^ (-k) * s := by
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, c, inv_zpow, zpow_neg]
    rw [e, mul_left_inj]
  · rw [← mul_assoc s, mul_left_inj]

/-! ### Where they meet -/

/-- `A` is a maximal abelian subgroup: it is abelian, and no larger subgroup that contains it is. -/
def MaximalAbelian {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ B : Subgroup G, A < B → ¬ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

/-- A subgroup that consists of the elements that commute with all of it is maximal abelian. -/
theorem maximal_of_centralises {G : Type*} [Group G] (A : Subgroup G)
    (h : ∀ g, (∀ a ∈ A, g * a = a * g) ↔ g ∈ A) : MaximalAbelian A := by
  refine ⟨fun a ha b hb => (h a).2 ha b hb, fun B hB c => ?_⟩
  obtain ⟨le, x, hx, nx⟩ := lt_iff_le_and_exists_mem_notMem.1 hB
  exact nx ((h x).1 fun a ha => c x hx a (le ha))

/-- Drill `dev.grp.cosets.normaliser-universal-property.best-answer/where-they-meet`. No: among the
permutations of `1, 2, 3, 4` the subgroup `A = {e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}` and the
subgroup `B` of the powers of `(1 3 2 4)` are different and maximal abelian, since each consists of
the elements that commute with all of it. Both contain `(1 2)(3 4) = (1 3 2 4)²`, and this does not
commute with `(1 2 3)`. In every group an element of two abelian subgroups commutes with all
elements of the subgroup that they generate. -/
theorem where_they_meet :
    (¬ ∀ (G : Type) [Group G] (A B : Subgroup G), A ≠ B → MaximalAbelian A → MaximalAbelian B →
      ∀ x ∈ A, x ∈ B → ∀ g, x * g = g * x) ∧
    (∃ A B : Subgroup (Equiv.Perm (Fin 4)), (A : Set (Equiv.Perm (Fin 4))) =
        {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} ∧
      B = zpowers c[0, 2, 1, 3] ∧ A ≠ B ∧ MaximalAbelian A ∧ MaximalAbelian B ∧
      (∀ g, (∀ a ∈ A, g * a = a * g) ↔ g ∈ A) ∧ (∀ g, (∀ b ∈ B, g * b = b * g) ↔ g ∈ B) ∧
      c[0, 1] * c[2, 3] ∈ A ∧ c[0, 1] * c[2, 3] ∈ B) ∧
    ((c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) = c[0, 2, 1, 3] ^ 2 ∧
      (c[0, 1] * c[2, 3] * c[0, 1, 2] : Equiv.Perm (Fin 4)) ≠
        c[0, 1, 2] * (c[0, 1] * c[2, 3])) ∧
    (∀ (G : Type*) [Group G] (A B : Subgroup G), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → ∀ x ∈ A, x ∈ B → ∀ g ∈ A ⊔ B, x * g = g * x) := by
  have mA : ∀ x, x ∈ four ↔ x ∈ fourSet := fun x => Iff.rfl
  have mB : ∀ x, x ∈ zpowers (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) ↔
      x ∈ ({1, c[0, 2, 1, 3], c[0, 2, 1, 3] ^ 2, c[0, 2, 1, 3] ^ 3} : Finset _) := by
    intro x
    rw [mem_powers (n := 4) (by norm_num) (by decide +kernel)]
    revert x; decide +kernel
  have cA : ∀ g, (∀ a ∈ four, g * a = a * g) ↔ g ∈ four := by
    simp only [mA]; decide +kernel
  have cB : ∀ g, (∀ b ∈ zpowers (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)), g * b = b * g) ↔
      g ∈ zpowers (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) := by
    simp only [mB]; decide +kernel
  have iA : c[0, 1] * c[2, 3] ∈ four := by rw [mA]; decide +kernel
  have iB : c[0, 1] * c[2, 3] ∈ zpowers (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) := by
    rw [mB]; decide +kernel
  have ne : four ≠ zpowers (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) := by
    intro h
    have : (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) ∈ four := h ▸ mem_zpowers _
    rw [mA] at this
    revert this; decide +kernel
  have nc : (c[0, 1] * c[2, 3] * c[0, 1, 2] : Equiv.Perm (Fin 4)) ≠
      c[0, 1, 2] * (c[0, 1] * c[2, 3]) := by decide +kernel
  have xA := maximal_of_centralises _ cA
  have xB := maximal_of_centralises _ cB
  refine ⟨fun h => nc (h _ four _ ne xA xB _ iA iB _),
    ⟨four, _, ?_, rfl, ne, xA, xB, cA, cB, iA, iB⟩, ⟨by decide +kernel, nc⟩, ?_⟩
  · change ((fourSet : Finset _) : Set (Equiv.Perm (Fin 4))) = _
    simp [fourSet]
  · intro G _ A B hA hB x xA xB g hg
    have le : A ⊔ B ≤ centralizer {x} := sup_le
      (fun a ha => mem_centralizer_singleton_iff.2 (hA a ha x xA))
      (fun b hb => mem_centralizer_singleton_iff.2 (hB b hb x xB))
    exact (mem_centralizer_singleton_iff.1 (le hg)).symm

end Arche.Drills.Items.BestAnswer
