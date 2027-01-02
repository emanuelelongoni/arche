import Arche.Lessons.GroupProofs.ProductsDirect1.Shared
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

/-!
# Automorphisms of a direct power
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect1.Power

open Shared

variable {G : Type*} [Group G] {n : ℕ}

/-- `G_i`: the tuples whose entries other than the `i`-th are `1`. -/
def axis (G : Type*) [Group G] {n : ℕ} (i : Fin n) : Subgroup (Fin n → G) where
  carrier := {x | ∀ k, k ≠ i → x k = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun hx hy k ne => by rw [Pi.mul_apply, hx k ne, hy k ne, one_mul]
  inv_mem' := fun hx k ne => by rw [Pi.inv_apply, hx k ne, inv_one]

/-- `B_i`: the tuples whose `i`-th entry is `1`, the complement of `G_i`. -/
def rest (G : Type*) [Group G] {n : ℕ} (i : Fin n) : Subgroup (Fin n → G) where
  carrier := {x | x i = 1}
  one_mem' := rfl
  mul_mem' := fun {x y} (hx : x i = 1) (hy : y i = 1) => by
    change x i * y i = 1
    rw [hx, hy, one_mul]
  inv_mem' := fun {x} (hx : x i = 1) => by
    change (x i)⁻¹ = 1
    rw [hx, inv_one]

theorem mem_axis {i : Fin n} {x : Fin n → G} : x ∈ axis G i ↔ ∀ k, k ≠ i → x k = 1 := Iff.rfl

theorem mem_rest {i : Fin n} {x : Fin n → G} : x ∈ rest G i ↔ x i = 1 := Iff.rfl

/-- `ι_i(g)`. -/
theorem single_mem (i : Fin n) (g : G) : (Pi.mulSingle i g : Fin n → G) ∈ axis G i :=
  fun _ ne => Pi.mulSingle_eq_of_ne (M := fun _ => G) ne g

theorem eq_single {i : Fin n} {x : Fin n → G} (hx : x ∈ axis G i) : x = Pi.mulSingle i (x i) := by
  funext k
  by_cases h : k = i
  · subst h; rw [Pi.mulSingle_eq_same]
  · rw [hx k h, Pi.mulSingle_eq_of_ne h]

theorem axis_normal (i : Fin n) : (axis G i).Normal :=
  ⟨fun x hx y k ne => by
    change y k * x k * (y k)⁻¹ = 1
    rw [hx k ne, mul_one, mul_inv_cancel]⟩

theorem rest_normal (i : Fin n) : (rest G i).Normal :=
  ⟨fun x (hx : x i = 1) y => by
    change y i * x i * (y i)⁻¹ = 1
    rw [hx, mul_one, mul_inv_cancel]⟩

theorem index_eq [Nontrivial G] {i j : Fin n} (h : axis G i ≤ axis G j) : i = j := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  by_contra ne
  exact hg ((Pi.mulSingle_eq_same (M := fun _ => G) i g).symm.trans (h (single_mem i g) i ne))

theorem axis_ne_bot [Nontrivial G] (i : Fin n) : axis G i ≠ ⊥ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro h
  have : (Pi.mulSingle i g : Fin n → G) = 1 := Subgroup.mem_bot.mp (h ▸ single_mem i g)
  exact hg (by rw [← Pi.mulSingle_eq_same (M := fun _ => G) i g, this, Pi.one_apply])

theorem inv_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ⁻¹ (σ i) = i := σ.symm_apply_apply i

theorem perm_inv (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ (σ⁻¹ i) = i := σ.apply_symm_apply i

/-- `Φ(α; σ)`, with the inverse `Φ(δ; σ⁻¹)` where `δ_i = α_{σ(i)}⁻¹`. -/
def Phi (α : Fin n → MulAut G) (σ : Equiv.Perm (Fin n)) : MulAut (Fin n → G) where
  toFun g i := α i (g (σ⁻¹ i))
  invFun g i := (α (σ i))⁻¹ (g (σ i))
  left_inv g := funext fun i => by simp
  right_inv g := funext fun i => by simp
  map_mul' g h := funext fun i => map_mul (α i) _ _

theorem Phi_apply (α : Fin n → MulAut G) (σ : Equiv.Perm (Fin n)) (g : Fin n → G) (i : Fin n) :
    Phi α σ g i = α i (g (σ⁻¹ i)) := rfl

/-- `Φ(α; σ)(ι_j(g)) = ι_{σ(j)}(α_{σ(j)}(g))`. -/
theorem Phi_single (α : Fin n → MulAut G) (σ : Equiv.Perm (Fin n)) (j : Fin n) (g : G) :
    Phi α σ (Pi.mulSingle j g) = Pi.mulSingle (σ j) (α (σ j) g) := by
  funext i
  rw [Phi_apply]
  by_cases h : i = σ j
  · subst h
    rw [inv_perm, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have h' : σ⁻¹ i ≠ j := fun e => h (by rw [← e, perm_inv])
    rw [Pi.mulSingle_eq_of_ne h', Pi.mulSingle_eq_of_ne h, map_one]

theorem Phi_axis (α : Fin n → MulAut G) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (axis G j).map (Phi α σ).toMonoidHom = axis G (σ j) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : Phi α σ y = _ := (congrArg (Phi α σ) (eq_single hy)).trans (Phi_single α σ j (y j))
    exact e ▸ single_mem _ _
  · intro hx
    refine ⟨Pi.mulSingle j ((α (σ j))⁻¹ (x (σ j))), single_mem _ _, ?_⟩
    refine (Phi_single α σ j _).trans ?_
    rw [MulAut.apply_inv_self]
    exact (eq_single hx).symm

/-- The multiplication rule. -/
theorem Phi_mul (α β : Fin n → MulAut G) (σ τ : Equiv.Perm (Fin n)) :
    Phi α σ * Phi β τ = Phi (fun i => α i * β (σ⁻¹ i)) (σ * τ) := by
  refine MulEquiv.ext fun g => funext fun i => ?_
  change α i (β (σ⁻¹ i) (g (τ⁻¹ (σ⁻¹ i)))) = α i (β (σ⁻¹ i) (g ((σ * τ)⁻¹ i)))
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- For non-trivial `G` the data are determined by the map. -/
theorem Phi_injective [Nontrivial G] :
    Function.Injective fun d : (Fin n → MulAut G) × Equiv.Perm (Fin n) => Phi d.1 d.2 := by
  rintro ⟨α, σ⟩ ⟨β, τ⟩ e
  have e : Phi α σ = Phi β τ := e
  have perm : σ = τ := Equiv.ext fun j => index_eq (G := G) (by
    rw [← Phi_axis α σ j, ← Phi_axis β τ j, e])
  subst perm
  refine Prod.ext (funext fun i => MulEquiv.ext fun g => ?_) rfl
  have h := congrFun (DFunLike.congr_fun e (Pi.mulSingle (σ⁻¹ i) g)) i
  rwa [Phi_single, Phi_single, perm_inv, Pi.mulSingle_eq_same,
    Pi.mulSingle_eq_same] at h

/-- The maps `Φ(α; σ)` form a subgroup of the automorphism group. -/
def PhiGroup (G : Type*) [Group G] (n : ℕ) : Subgroup (MulAut (Fin n → G)) where
  carrier := {φ | ∃ α σ, φ = Phi α σ}
  one_mem' := ⟨fun _ => 1, 1, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨α, σ, rfl⟩ ⟨β, τ, rfl⟩
    exact ⟨_, _, Phi_mul α β σ τ⟩
  inv_mem' := by
    rintro _ ⟨α, σ, rfl⟩
    refine ⟨fun i => (α (σ i))⁻¹, σ⁻¹, (eq_inv_of_mul_eq_one_right ?_).symm⟩
    rw [Phi_mul, mul_inv_cancel]
    refine MulEquiv.ext fun g => funext fun i => ?_
    rw [Phi_apply, perm_inv, mul_inv_cancel]
    rfl

theorem card_PhiGroup [Nontrivial G] :
    Nat.card (PhiGroup G n) = Nat.card (MulAut G) ^ n * n.factorial := by
  let f : (Fin n → MulAut G) × Equiv.Perm (Fin n) → PhiGroup G n := fun d => ⟨Phi d.1 d.2, _, _, rfl⟩
  have bij : Function.Bijective f :=
    ⟨fun _ _ e => Phi_injective (congrArg Subtype.val e), by
      rintro ⟨_, α, σ, rfl⟩
      exact ⟨(α, σ), rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]

/-- Homomorphisms that agree on every `G_j` are equal. -/
theorem eq_of_single {φ ψ : MulAut (Fin n → G)}
    (h : ∀ j g, φ (Pi.mulSingle j g) = ψ (Pi.mulSingle j g)) : φ = ψ := by
  have : φ.toMonoidHom = ψ.toMonoidHom :=
    MonoidHom.pi_ext fun j g => h j g
  exact MulEquiv.ext fun x => DFunLike.congr_fun this x

/-- The end of parts 2 and 3: an automorphism that maps each factor onto a factor is one of the
`Φ(α; σ)`, with `α_{σ(j)} = p_{σ(j)} φ ι_j`. -/
theorem exists_Phi [Nontrivial G] (φ : MulAut (Fin n → G))
    (h : ∀ j, ∃ i, (axis G j).map φ.toMonoidHom = axis G i) : ∃ α σ, φ = Phi α σ := by
  choose s hs using h
  have inj : Function.Injective s := fun j k e => index_eq (G := G)
    ((Subgroup.map_injective (f := φ.toMonoidHom) φ.injective (by rw [hs, hs, e])).le)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s ⟨inj, Finite.surjective_of_injective inj⟩
  have image : ∀ j g, φ (Pi.mulSingle j g) = Pi.mulSingle (σ j) (φ (Pi.mulSingle j g) (σ j)) :=
    fun j g => eq_single (hs j ▸ ⟨_, single_mem j g, rfl⟩)
  have bij : ∀ j, Function.Bijective fun g => φ (Pi.mulSingle j g) (σ j) := by
    intro j
    constructor
    · intro g g' e
      have e : φ (Pi.mulSingle j g) (σ j) = φ (Pi.mulSingle j g') (σ j) := e
      have := φ.injective ((image j g).trans (e ▸ (image j g').symm))
      exact Pi.mulSingle_injective j this
    · intro g
      have mem : (Pi.mulSingle (σ j) g : Fin n → G) ∈ (axis G j).map φ.toMonoidHom :=
        (hs j).symm ▸ single_mem (σ j) g
      obtain ⟨x, hx, e⟩ := mem
      refine ⟨x j, ?_⟩
      have e : φ x = Pi.mulSingle (σ j) g := e
      change φ (Pi.mulSingle j (x j)) (σ j) = g
      rw [← eq_single hx, e, Pi.mulSingle_eq_same]
  let a : Fin n → MulAut G := fun j => MulEquiv.ofBijective
    (MonoidHom.mk' (fun g => φ (Pi.mulSingle j g) (σ j)) fun g g' => by
      rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply]) (bij j)
  refine ⟨fun i => a (σ⁻¹ i), σ, eq_of_single fun j g => ?_⟩
  rw [Phi_single, inv_perm]
  exact image j g

/-! ### Part 2: simple non-abelian groups -/

/-- A minimal normal subgroup. -/
def MinimalNormal {K : Type*} [Group K] (N : Subgroup K) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup K, M.Normal → M ≠ ⊥ → M ≤ N → M = N

theorem MinimalNormal.map {K : Type*} [Group K] {N : Subgroup K} (h : MinimalNormal N)
    (φ : MulAut K) : MinimalNormal (N.map φ.toMonoidHom) := by
  refine ⟨h.1.map _ φ.surjective,
    fun e => h.2.1 ((Subgroup.map_eq_bot_iff_of_injective _ φ.injective).mp e),
    fun M hM ne le => ?_⟩
  have back : (M.comap φ.toMonoidHom).map φ.toMonoidHom = M :=
    Subgroup.map_comap_eq_self_of_surjective φ.surjective M
  rw [← back, h.2.2 (M.comap φ.toMonoidHom) (hM.comap _)]
  · intro e
    exact ne (by rw [← back, e, Subgroup.map_bot])
  · intro x hx
    obtain ⟨y, hy, e⟩ := le hx
    exact φ.injective e ▸ hy

/-- A non-trivial normal subgroup of `Gⁿ` contains some `G_i`, for `G` simple with trivial centre:
the commutator with a suitable `ι_i(y)` is a non-trivial element of `N ∩ G_i`. -/
theorem contains_axis [IsSimpleGroup G] (centre : Subgroup.center G = ⊥) {N : Subgroup (Fin n → G)}
    (hN : N.Normal) (ne : N ≠ ⊥) : ∃ i, axis G i ≤ N := by
  obtain ⟨⟨x, hx⟩, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  have x1 : x ≠ 1 := fun e => h1 (Subtype.ext e)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp x1
  have hi : x i ≠ 1 := hi
  obtain ⟨y, hy⟩ : ∃ y, y * x i ≠ x i * y := by
    by_contra! all
    have : x i ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr all
    rw [centre] at this
    exact hi (Subgroup.mem_bot.mp this)
  let Y : Fin n → G := Pi.mulSingle i y
  have cN : x * Y * x⁻¹ * Y⁻¹ ∈ N := by
    have : x * Y * x⁻¹ * Y⁻¹ = x * (Y * x⁻¹ * Y⁻¹) := by simp only [mul_assoc]
    exact this ▸ N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) Y)
  have cA : x * Y * x⁻¹ * Y⁻¹ ∈ axis G i := fun k hk => by
    change x k * Y k * (x k)⁻¹ * (Y k)⁻¹ = 1
    rw [show Y k = 1 from Pi.mulSingle_eq_of_ne (M := fun _ => G) hk y, mul_one, mul_inv_cancel, inv_one, mul_one]
  have ci : (x * Y * x⁻¹ * Y⁻¹) i ≠ 1 := by
    change x i * Y i * (x i)⁻¹ * (Y i)⁻¹ ≠ 1
    rw [show Y i = y from Pi.mulSingle_eq_same (M := fun _ => G) i y]
    intro e
    exact hy (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e)).symm
  let I : Subgroup G := N.comap (MonoidHom.mulSingle (fun _ => G) i)
  have all : I = ⊤ := by
    refine ((hN.comap (MonoidHom.mulSingle (fun _ => G) i)).eq_bot_or_eq_top).resolve_left
      fun e => ci ?_
    have : (x * Y * x⁻¹ * Y⁻¹) i ∈ I := by
      change Pi.mulSingle i ((x * Y * x⁻¹ * Y⁻¹) i) ∈ N
      rwa [← eq_single cA]
    exact Subgroup.mem_bot.mp ((show I = ⊥ from e) ▸ this)
  refine ⟨i, fun z hz => ?_⟩
  have : z i ∈ I := all ▸ Subgroup.mem_top _
  rw [eq_single hz]
  exact this

/-- The minimal normal subgroups of `Gⁿ` are exactly `G_1, …, G_n`. -/
theorem minimalNormal_iff [IsSimpleGroup G] (centre : Subgroup.center G = ⊥)
    (N : Subgroup (Fin n → G)) : MinimalNormal N ↔ ∃ i, N = axis G i := by
  constructor
  · rintro ⟨normal, ne, least⟩
    obtain ⟨i, le⟩ := contains_axis centre normal ne
    exact ⟨i, (least _ (axis_normal i) (axis_ne_bot i) le).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨axis_normal i, axis_ne_bot i, fun M hM ne le => ?_⟩
    obtain ⟨j, hj⟩ := contains_axis centre hM ne
    obtain rfl := index_eq (hj.trans le)
    exact le_antisymm le hj

/-! ### Part 3: centreless groups that do not split -/

/-- For trivial centre, `G_j` is the centraliser of its complement. -/
theorem mem_axis_of_commute (centre : Subgroup.center G = ⊥) {j : Fin n} {x : Fin n → G}
    (h : ∀ m ∈ rest G j, x * m = m * x) : x ∈ axis G j := by
  intro k ne
  have : x k ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => by
    have := congrFun (h (Pi.mulSingle k g) (Pi.mulSingle_eq_of_ne (M := fun _ => G) ne.symm g)) k
    simpa using this.symm
  rw [centre] at this
  exact Subgroup.mem_bot.mp this

theorem commute_of_mem {j : Fin n} {x m : Fin n → G} (hx : x ∈ axis G j) (hm : m ∈ rest G j) :
    x * m = m * x := by
  funext k
  rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h : k = j
  · subst h; rw [show m k = 1 from hm, mul_one, one_mul]
  · rw [hx k h, mul_one, one_mul]

/-- An indecomposable factor `φ(G_j)` lies in one of the `G_i`: it is the product of its
intersections with `G_i` and with the complement of `G_i`, for each `i`. -/
theorem image_le_axis [Nontrivial G] (centre : Subgroup.center G = ⊥) (split : NoSplitting G)
    (φ : MulAut (Fin n → G)) (j : Fin n) :
    ∃ i, (axis G j).map φ.toMonoidHom ≤ axis G i := by
  -- the component in `G_i` of an element of `K = φ(G_j)` lies in `K`
  have component : ∀ i, ∀ k ∈ axis G j,
      φ.symm (Pi.mulSingle i (φ k i)) ∈ axis G j := by
    intro i k hk
    refine mem_axis_of_commute centre fun m hm => φ.injective ?_
    rw [map_mul, map_mul, φ.apply_symm_apply]
    have c : φ k * φ m = φ m * φ k := by rw [← map_mul, ← map_mul, commute_of_mem hk hm]
    funext l
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases h : l = i
    · subst h
      rw [Pi.mulSingle_eq_same]
      exact congrFun c l
    · rw [Pi.mulSingle_eq_of_ne h, mul_one, one_mul]
  -- so the copy of `K` splits along `G_i` and the complement
  let ι : G →* (Fin n → G) := MonoidHom.mulSingle (fun _ => G) j
  let A : Fin n → Subgroup G := fun i => (axis G i).comap (φ.toMonoidHom.comp ι)
  let B : Fin n → Subgroup G := fun i => (rest G i).comap (φ.toMonoidHom.comp ι)
  have hι : Function.Injective (φ.toMonoidHom.comp ι) :=
    φ.injective.comp (Pi.mulSingle_injective (M := fun _ => G) j)
  have decomposition : ∀ i, Internal (A i) (B i) := by
    intro i
    refine ⟨(axis_normal i).comap _, (rest_normal i).comap _, ?_, ?_⟩
    · rw [eq_top_iff]
      intro g _
      let k : Fin n → G := Pi.mulSingle j g
      have hc := component i k (single_mem j g)
      let a : G := φ.symm (Pi.mulSingle i (φ k i)) j
      have ha : φ (Pi.mulSingle j a) = Pi.mulSingle i (φ k i) := by
        rw [← eq_single hc, φ.apply_symm_apply]
      have aA : a ∈ A i := by
        change φ (Pi.mulSingle j a) ∈ axis G i
        rw [ha]
        exact single_mem _ _
      have bB : a⁻¹ * g ∈ B i := by
        change φ (Pi.mulSingle j (a⁻¹ * g)) i = 1
        rw [Pi.mulSingle_mul, Pi.mulSingle_inv, map_mul, map_inv, ha, Pi.mul_apply, Pi.inv_apply,
          Pi.mulSingle_eq_same]
        exact inv_mul_cancel _
      have := Subgroup.mul_mem_sup aA bB
      rwa [mul_inv_cancel_left] at this
    · rw [eq_bot_iff]
      rintro g ⟨ga, gb⟩
      have ga : φ (ι g) ∈ axis G i := ga
      have gb : φ (ι g) i = 1 := gb
      have : φ (ι g) = 1 := by rw [eq_single ga, gb, Pi.mulSingle_one]
      exact Subgroup.mem_bot.mpr (hι (this.trans (map_one (φ.toMonoidHom.comp ι)).symm))
  -- not all `A i` are trivial
  obtain ⟨i, hi⟩ : ∃ i, B i = ⊥ := by
    by_contra! none
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    refine hg (hι ((funext fun i => ?_ : _ = (1 : Fin n → G)).trans (map_one _).symm))
    have Atriv : A i = ⊥ := (split _ _ (decomposition i)).resolve_right (none i)
    have full := (decomposition i).full
    rw [Atriv, bot_sup_eq] at full
    have : g ∈ B i := full ▸ Subgroup.mem_top g
    exact this
  refine ⟨i, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have full := (decomposition i).full
  rw [hi, sup_bot_eq] at full
  have : x j ∈ A i := full ▸ Subgroup.mem_top _
  have : φ (Pi.mulSingle j (x j)) ∈ axis G i := this
  rwa [← eq_single hx] at this

/-- So `φ` permutes the factors: apply the last lemma to `φ` and to `φ⁻¹`. -/
theorem image_eq_axis [Nontrivial G] (centre : Subgroup.center G = ⊥) (split : NoSplitting G)
    (φ : MulAut (Fin n → G)) (j : Fin n) :
    ∃ i, (axis G j).map φ.toMonoidHom = axis G i := by
  obtain ⟨i, hi⟩ := image_le_axis centre split φ j
  obtain ⟨l, hl⟩ := image_le_axis centre split φ.symm i
  have jl : axis G j ≤ axis G l := fun x hx => by
    have := hl ⟨φ x, hi ⟨x, hx, rfl⟩, rfl⟩
    rwa [show φ.symm.toMonoidHom (φ x) = x from φ.symm_apply_apply x] at this
  obtain rfl := index_eq jl
  exact ⟨i, le_antisymm hi fun y hy => ⟨φ.symm y, hl ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩

/-- Certifies `grp.products.aut-of-power.proof-permute-minimal-normal-factors`. Part 1: `Φ(α; σ)` is
the automorphism with the stated formula, it carries `G_j` onto `G_{σ(j)}`, the multiplication rule
holds, these maps form a subgroup, they are different for different data if `G` is non-trivial, and
for finite non-trivial `G` there are `|Aut G|ⁿ n!` of them. Part 2: for simple non-abelian `G` every
automorphism of `Gⁿ` is one of them. Part 3: the same if `G` has trivial centre and is not the
internal direct product of two non-trivial normal subgroups. -/
theorem automorphisms_of_power (G : Type*) [Group G] (n : ℕ) :
    ((∀ (α : Fin n → MulAut G) (σ : Equiv.Perm (Fin n)) (g : Fin n → G) (i : Fin n),
        Phi α σ g i = α i (g (σ⁻¹ i))) ∧
      (∀ (α : Fin n → MulAut G) (σ : Equiv.Perm (Fin n)) (j : Fin n),
        (axis G j).map (Phi α σ).toMonoidHom = axis G (σ j)) ∧
      (∀ (α β : Fin n → MulAut G) (σ τ : Equiv.Perm (Fin n)),
        Phi α σ * Phi β τ = Phi (fun i => α i * β (σ⁻¹ i)) (σ * τ)) ∧
      (∃ S : Subgroup (MulAut (Fin n → G)), (∀ φ, φ ∈ S ↔ ∃ α σ, φ = Phi α σ) ∧
        (Nontrivial G → Finite G → Nat.card S = Nat.card (MulAut G) ^ n * n.factorial)) ∧
      (Nontrivial G → ∀ (α β : Fin n → MulAut G) (σ τ : Equiv.Perm (Fin n)),
        Phi α σ = Phi β τ → α = β ∧ σ = τ)) ∧
    (IsSimpleGroup G → (¬ ∀ x y : G, x * y = y * x) →
      ∀ φ : MulAut (Fin n → G), ∃ α σ, φ = Phi α σ) ∧
    (Subgroup.center G = ⊥ → (∀ A K : Subgroup G, Internal A K → A = ⊥ ∨ K = ⊥) →
      ∀ φ : MulAut (Fin n → G), ∃ α σ, φ = Phi α σ) := by
  refine ⟨⟨Phi_apply, Phi_axis, Phi_mul, ⟨PhiGroup G n, fun _ => Iff.rfl, fun _ _ => card_PhiGroup⟩,
    fun _ α β σ τ e => Prod.ext_iff.mp (Phi_injective (a₁ := (α, σ)) (a₂ := (β, τ)) e)⟩, ?_, ?_⟩
  · intro _ nonabelian φ
    have centre : Subgroup.center G = ⊥ :=
      (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top.resolve_right fun top =>
        nonabelian fun x y => (Subgroup.mem_center_iff.mp (top ▸ Subgroup.mem_top y) x)
    refine exists_Phi φ fun j => (minimalNormal_iff centre _).mp ?_
    exact ((minimalNormal_iff centre _).mpr ⟨j, rfl⟩).map φ
  · intro centre split φ
    cases subsingleton_or_nontrivial G with
    | inl _ => exact ⟨fun _ => 1, 1, MulEquiv.ext fun _ => Subsingleton.elim _ _⟩
    | inr _ => exact exists_Phi φ (image_eq_axis centre split φ)

end Arche.Lessons.GroupProofs.ProductsDirect1.Power
