import Arche.Lessons.First.L1Spaces.Quotients
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-!
# What a quotient forgets

A shear that moves every complement of a line, lists up to a common shift, and the two
isomorphisms for dividing twice.
-/

namespace Arche.Lessons.First.L1Spaces.Forget

open Quotients

universe u v

/-- The isomorphism theorem in the form in which the atoms use it: a surjective linear map with
kernel `N` identifies `V / N` with its target. -/
theorem iso_of_surjective {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y) (hT : Function.Surjective T)
    (N : Submodule K V) (hN : LinearMap.ker T = N) :
    ∃ e : (V ⧸ N) ≃ₗ[K] Y, ∀ v : V, e (Submodule.Quotient.mk v) = T v := by
  subst hN
  obtain ⟨e, he⟩ := quotient_by_kernel T
  exact ⟨e.trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hT)), he⟩

section Shear

variable (K : Type u) [Field K]

/-- The line `{(x, 0)}` in the plane. -/
def line : Submodule K (K × K) := LinearMap.ker (LinearMap.snd K K K)

/-- The shear `(x, y) ↦ (x + y, y)` with the inverse `(x, y) ↦ (x - y, y)`. -/
def shear : (K × K) ≃ₗ[K] (K × K) where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' r p := by ext <;> simp; ring
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

variable {K}

theorem mem_line (p : K × K) : p ∈ line K ↔ ∃ x : K, p = (x, 0) := by
  constructor
  · intro h
    exact ⟨p.1, Prod.ext rfl h⟩
  · rintro ⟨x, rfl⟩
    rfl

/-- The shear keeps the line. -/
theorem shear_line : (line K).map (shear K).toLinearMap = line K := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hp
    obtain ⟨x, rfl⟩ := (mem_line p).1 hp
    exact ⟨(x, 0), (mem_line _).2 ⟨x, rfl⟩, by simp [shear]⟩

/-- Every complement of the line moves. -/
theorem complement_moves (C : Submodule K (K × K)) (hsum : line K ⊔ C = ⊤)
    (hint : line K ⊓ C = ⊥) : C.map (shear K).toLinearMap ≠ C := by
  intro hC
  have hnot : ¬ C ≤ line K := by
    intro h
    rw [sup_eq_left.2 h] at hsum
    have : ((0, 1) : K × K) ∈ line K := hsum ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : K) = 0 from this)
  obtain ⟨⟨a, b⟩, hab, hb⟩ := Set.not_subset.1 hnot
  have hb' : b ≠ 0 := fun h => hb h
  have hc : ((b⁻¹ * a, 1) : K × K) ∈ C := by
    have := C.smul_mem b⁻¹ hab
    rwa [Prod.smul_mk, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hb'] at this
  have hfc : ((b⁻¹ * a + 1, 1) : K × K) ∈ C := by
    rw [← hC]
    exact ⟨_, hc, rfl⟩
  have hd : ((1, 0) : K × K) ∈ C := by
    have := C.sub_mem hfc hc
    rwa [Prod.mk_sub_mk, add_sub_cancel_left, sub_self] at this
  have h0 : ((1, 0) : K × K) ∈ line K ⊓ C := ⟨(mem_line _).2 ⟨1, rfl⟩, hd⟩
  rw [hint] at h0
  exact one_ne_zero (congrArg Prod.fst ((Submodule.mem_bot K).1 h0))

/-- A linear bijection that keeps `W` acts on the quotient by `v + W ↦ f v + W`. -/
theorem acts_on_quotient {V : Type v} [AddCommGroup V] [Module K V] (W : Submodule K V)
    (f : V ≃ₗ[K] V) (hf : W.map f.toLinearMap = W) :
    ∃ g : (V ⧸ W) →ₗ[K] V ⧸ W,
      ∀ v : V, g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f v) := by
  obtain ⟨g, -, -, hg, -⟩ := (quotient_maps (Y := V ⧸ W) W).1 (W.mkQ ∘ₗ f.toLinearMap) (by
    intro w hw
    refine (Submodule.Quotient.mk_eq_zero W).2 ?_
    rw [← hf]
    exact ⟨w, hw, rfl⟩)
  exact ⟨g, hg⟩

/-- `lin.spaces.false-kept-complement.witness`. Over any field, the shear `(x, y) ↦ (x + y, y)`
keeps the line `{(x, 0)}` and moves each of its complements, so the claim is false. What is true:
every linear bijection with `f W = W` acts on `V / W`, and the shear acts there as the
identity. -/
theorem kept_complement_witness (K : Type u) [Field K] :
    ((∀ p : K × K, p ∈ line K ↔ ∃ x : K, p = (x, 0)) ∧
      (∀ x y : K, shear K (x, y) = (x + y, y) ∧ (shear K).symm (x, y) = (x - y, y)) ∧
      (line K).map (shear K).toLinearMap = line K ∧
      ∀ C : Submodule K (K × K), line K ⊔ C = ⊤ → line K ⊓ C = ⊥ →
        C.map (shear K).toLinearMap ≠ C) ∧
    (¬ ∀ (V : Type u) [AddCommGroup V] [Module K V] (W : Submodule K V),
      ∃ C : Submodule K V, W ⊔ C = ⊤ ∧ W ⊓ C = ⊥ ∧
        ∀ f : V ≃ₗ[K] V, W.map f.toLinearMap = W → C.map f.toLinearMap = C) ∧
    (∀ (V : Type v) [AddCommGroup V] [Module K V] (W : Submodule K V) (f : V ≃ₗ[K] V),
      W.map f.toLinearMap = W → ∃ g : (V ⧸ W) →ₗ[K] V ⧸ W,
        ∀ v : V, g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f v)) ∧
    (∀ g : ((K × K) ⧸ line K) →ₗ[K] (K × K) ⧸ line K,
      (∀ p, g (Submodule.Quotient.mk p) = Submodule.Quotient.mk (shear K p)) →
        g = LinearMap.id) := by
  refine ⟨⟨mem_line, fun _ _ => ⟨rfl, rfl⟩, shear_line, complement_moves⟩, ?_,
    fun V _ _ W f hf => acts_on_quotient W f hf, ?_⟩
  · intro h
    obtain ⟨C, h1, h2, h3⟩ := h (K × K) (line K)
    exact complement_moves C h1 h2 (h3 (shear K) shear_line)
  · intro g hg
    apply LinearMap.ext
    intro q
    obtain ⟨⟨x, y⟩, rfl⟩ := (line K).mkQ_surjective q
    refine (hg (x, y)).trans ((Submodule.Quotient.eq _).2 ((mem_line _).2 ⟨y, ?_⟩))
    change ((x + y, y) : K × K) - (x, y) = (y, 0)
    rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self]

end Shear

section Differences

variable (K : Type u) [Field K] (n : ℕ)

/-- The line of the columns `(t, …, t)`. The number of entries is `n + 1`, so it is at least `1`. -/
def constants : Submodule K (Fin (n + 1) → K) := Submodule.span K {fun _ => 1}

/-- The successive differences of a list. -/
def differences : (Fin (n + 1) → K) →ₗ[K] (Fin n → K) where
  toFun x i := x i.succ - x i.castSucc
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable {K n}

theorem mem_constants (x : Fin (n + 1) → K) : x ∈ constants K n ↔ ∃ t : K, x = fun _ => t := by
  rw [constants, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ext; simp⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ext; simp⟩

/-- Two lists are in one coset exactly if one arises from the other by a common shift. -/
theorem same_coset (x x' : Fin (n + 1) → K) :
    (Submodule.Quotient.mk x : _ ⧸ constants K n) = Submodule.Quotient.mk x' ↔
      ∃ t : K, x = fun i => x' i + t := by
  rw [Submodule.Quotient.eq, mem_constants]
  constructor
  · rintro ⟨t, h⟩
    exact ⟨t, by ext i; rw [← congrFun h i, Pi.sub_apply]; ring⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ext i; simp⟩

/-- The kernel consists of the columns with equal entries. -/
theorem ker_differences : LinearMap.ker (differences K n) = constants K n := by
  ext x
  rw [mem_constants, LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨x 0, funext fun i => ?_⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (sub_eq_zero.1 (congrFun h i)).trans ih
  · rintro ⟨t, rfl⟩
    ext i
    exact sub_self t

/-- The list with given differences that starts with `0`: `x₁ = 0` and `xᵢ₊₁ = xᵢ + dᵢ`. -/
def rebuild (d : Fin n → K) : ℕ → K
  | 0 => 0
  | k + 1 => rebuild d k + if h : k < n then d ⟨k, h⟩ else 0

theorem differences_surjective : Function.Surjective (differences K n) := by
  intro d
  refine ⟨fun i => rebuild d i, funext fun i => ?_⟩
  change rebuild d (i.val + 1) - rebuild d i.val = d i
  rw [rebuild, dite_eq_left i.2, add_sub_cancel_left]

/-- The corner of the cube with the coordinates `1` where `b` is true and `0` elsewhere. -/
def corner (b : Fin 3 → Bool) : Fin 3 → ℝ := fun i => if b i then 1 else 0

/-- Which corners have the same picture. -/
theorem same_picture (b b' : Fin 3 → Bool) :
    (Submodule.Quotient.mk (corner b) : _ ⧸ constants ℝ 2) = Submodule.Quotient.mk (corner b') ↔
      b = b' ∨ (b = fun _ => false) ∧ (b' = fun _ => true) ∨
        (b = fun _ => true) ∧ (b' = fun _ => false) := by
  have key : (Submodule.Quotient.mk (corner b) : _ ⧸ constants ℝ 2) =
      Submodule.Quotient.mk (corner b') ↔
        corner b 1 - corner b 0 = corner b' 1 - corner b' 0 ∧
        corner b 2 - corner b 1 = corner b' 2 - corner b' 1 := by
    rw [Submodule.Quotient.eq, ← ker_differences, LinearMap.mem_ker, map_sub, sub_eq_zero]
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
  rw [key]
  have three : ∀ f g : Fin 3 → Bool, f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by decide
  rw [three b b', three b, three b', three b, three b']
  simp only [corner]
  generalize b 0 = x, b 1 = y, b 2 = z, b' 0 = x', b' 1 = y', b' 2 = z'
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;> norm_num

/-- The eight corners give seven points of the quotient. -/
theorem seven_points :
    (Set.range fun b : Fin 3 → Bool =>
      (Submodule.Quotient.mk (corner b) : _ ⧸ constants ℝ 2)).ncard = 7 := by
  classical
  let q : (Fin 3 → Bool) → (Fin 3 → ℝ) ⧸ constants ℝ 2 := fun b => Submodule.Quotient.mk (corner b)
  let s : Finset (Fin 3 → Bool) := Finset.univ.filter fun b => b ≠ fun _ => true
  have hr : Set.range q = q '' (s : Set (Fin 3 → Bool)) := by
    ext p
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hb : b = fun _ => true
      · exact ⟨fun _ => false, by simp [s, funext_iff],
          (same_picture _ _).2 (Or.inr (Or.inl ⟨rfl, hb⟩))⟩
      · exact ⟨b, by simp [s, hb], rfl⟩
    · rintro ⟨b, -, rfl⟩
      exact ⟨b, rfl⟩
  have hinj : Set.InjOn q (s : Set (Fin 3 → Bool)) := by
    intro b hb b' hb' h
    have h1 : b ≠ fun _ => true := (Finset.mem_filter.1 hb).2
    have h2 : b' ≠ fun _ => true := (Finset.mem_filter.1 hb').2
    rcases (same_picture b b').1 h with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h2
    · exact absurd h h1
  change (Set.range q).ncard = 7
  rw [hr, hinj.ncard_image, Set.ncard_coe_finset]
  decide

/-- The picture on the plane at right angles to `(1, 1, 1)`: subtract the mean from each entry. -/
noncomputable def flat : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := x i - (x 0 + x 1 + x 2) / 3
  map_add' x y := by ext i; simp only [Pi.add_apply]; ring
  map_smul' r x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The square of the distance of two points of space. -/
def distSq (x y : Fin 3 → ℝ) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2

theorem ker_flat : LinearMap.ker flat = constants ℝ 2 := by
  ext x
  rw [mem_constants, LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨(x 0 + x 1 + x 2) / 3, funext fun i => sub_eq_zero.1 (congrFun h i)⟩
  · rintro ⟨t, rfl⟩
    ext i
    change t - (t + t + t) / 3 = 0
    ring

/-- The six other corners, in the order in which one meets them around the picture. -/
def around : Fin 6 → Fin 3 → Bool :=
  ![![true, false, false], ![true, true, false], ![false, true, false],
    ![false, true, true], ![false, false, true], ![true, false, true]]

/-- `lin.spaces.eg-differences`. Lists of `n + 1` entries modulo the constant lists: cosets are
common shifts; the difference map is linear and surjective, its kernel is the line of the constant
lists, and it identifies the quotient with `Kⁿ`. For the cube, the corners `(0,0,0)` and `(1,1,1)`
have one picture, all others are different, there are seven points, and seen along `(1,1,1)` the
six others form a regular hexagon around the seventh. -/
theorem eg_differences :
    (∀ (K : Type u) [Field K] (n : ℕ),
      (constants K n = Submodule.span K {fun _ => 1} ∧ (fun _ => 1 : Fin (n + 1) → K) ≠ 0) ∧
      (∀ x : Fin (n + 1) → K, x ∈ constants K n ↔ ∃ t : K, x = fun _ => t) ∧
      (∀ x x' : Fin (n + 1) → K,
        (Submodule.Quotient.mk x : _ ⧸ constants K n) = Submodule.Quotient.mk x' ↔
          ∃ t : K, x = fun i => x' i + t) ∧
      (∀ (x : Fin (n + 1) → K) (i : Fin n), differences K n x i = x i.succ - x i.castSucc) ∧
      LinearMap.ker (differences K n) = constants K n ∧
      Function.Surjective (differences K n) ∧
      ∃ e : ((Fin (n + 1) → K) ⧸ constants K n) ≃ₗ[K] (Fin n → K),
        ∀ x, e (Submodule.Quotient.mk x) = differences K n x) ∧
    (∀ (b : Fin 3 → Bool) (i : Fin 3), corner b i = if b i then 1 else 0) ∧
    (∀ b b' : Fin 3 → Bool,
      (Submodule.Quotient.mk (corner b) : _ ⧸ constants ℝ 2) =
          Submodule.Quotient.mk (corner b') ↔
        b = b' ∨ (b = fun _ => false) ∧ (b' = fun _ => true) ∨
          (b = fun _ => true) ∧ (b' = fun _ => false)) ∧
    (Set.range fun b : Fin 3 → Bool =>
      (Submodule.Quotient.mk (corner b) : _ ⧸ constants ℝ 2)).ncard = 7 ∧
    ((∀ (x : Fin 3 → ℝ) (i : Fin 3), flat x i = x i - (x 0 + x 1 + x 2) / 3) ∧
      LinearMap.ker flat = constants ℝ 2 ∧
      (∀ x : Fin 3 → ℝ, flat x 0 + flat x 1 + flat x 2 = 0) ∧
      flat (corner fun _ => false) = 0 ∧ flat (corner fun _ => true) = 0 ∧
      Function.Injective around ∧
      (∀ k, around k ≠ (fun _ => false) ∧ around k ≠ fun _ => true) ∧
      (∀ k, distSq (flat (corner (around k))) 0 = 2 / 3) ∧
      (∀ k, distSq (flat (corner (around k))) (flat (corner (around (k + 1)))) = 2 / 3) ∧
      ∀ k, flat (corner (around (k + 3))) = -flat (corner (around k))) := by
  refine ⟨fun K _ n => ⟨⟨rfl, fun h => one_ne_zero (congrFun h 0)⟩, mem_constants,
    same_coset, fun _ _ => rfl, ker_differences,
    differences_surjective, iso_of_surjective _ differences_surjective _ ker_differences⟩,
    fun _ _ => rfl, same_picture, seven_points, fun _ _ => rfl, ker_flat,
    ?_, ?_, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro x
    change x 0 - (x 0 + x 1 + x 2) / 3 + (x 1 - (x 0 + x 1 + x 2) / 3) +
      (x 2 - (x 0 + x 1 + x 2) / 3) = 0
    ring
  · ext i; simp [flat, corner]
  · ext i; norm_num [flat, corner]
  · intro k
    fin_cases k <;> norm_num [distSq, flat, corner, around]
  · intro k
    fin_cases k <;> norm_num [distSq, flat, corner, around]
  · intro k
    ext i
    fin_cases k <;> fin_cases i <;> norm_num [flat, corner, around]

end Differences

section Twice

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- Step 1. The map `v + U ↦ v + W`, its kernel `W / U`, and the first isomorphism. -/
theorem first_map (U W : Submodule K V) (hUW : U ≤ W) :
    ∃ Q : Submodule K (V ⧸ U),
      (Q : Set (V ⧸ U)) = {q | ∃ w ∈ W, q = Submodule.Quotient.mk w} ∧
      ∃ φ : (V ⧸ U) →ₗ[K] V ⧸ W,
        (∀ v : V, φ (Submodule.Quotient.mk v) = Submodule.Quotient.mk v) ∧
        Function.Surjective φ ∧ LinearMap.ker φ = Q ∧
        ∃ e : ((V ⧸ U) ⧸ Q) ≃ₗ[K] V ⧸ W, ∀ v : V,
          e (Submodule.Quotient.mk (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v := by
  obtain ⟨φ, -, -, hφ, himage, hker⟩ := (quotient_maps (Y := V ⧸ W) U).1 W.mkQ
    (fun u hu => (Submodule.Quotient.mk_eq_zero W).2 (hUW hu))
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, himage, LinearMap.range_eq_top]
    exact W.mkQ_surjective
  refine ⟨LinearMap.ker φ, ?_, φ, hφ, hsurj, rfl, ?_⟩
  · rw [hker]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, (Submodule.Quotient.mk_eq_zero W).1 hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, (Submodule.Quotient.mk_eq_zero W).2 hv, rfl⟩
  · obtain ⟨e, he⟩ := iso_of_surjective φ hsurj _ rfl
    exact ⟨e, fun v => (he _).trans (hφ v)⟩

/-- Step 2. The map `w ↦ w + U` from `W` to `(U + W) / U`, its kernel `U ∩ W`, and the second
isomorphism. -/
theorem second_map (U W : Submodule K V) :
    ∃ ψ : W →ₗ[K] (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype),
      (∀ w : W, ψ w = Submodule.Quotient.mk ⟨w, Submodule.mem_sup_right w.2⟩) ∧
      Function.Surjective ψ ∧ LinearMap.ker ψ = (U ⊓ W).comap W.subtype ∧
      ∃ e : (W ⧸ (U ⊓ W).comap W.subtype) ≃ₗ[K] (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype),
        ∀ w : W, e (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk ⟨w, Submodule.mem_sup_right w.2⟩ := by
  let ι : W →ₗ[K] ↥(U ⊔ W) :=
    { toFun := fun w => ⟨w, Submodule.mem_sup_right w.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : W →ₗ[K] (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype) := Submodule.mkQ _ ∘ₗ ι
  have hker : LinearMap.ker ψ = (U ⊓ W).comap W.subtype := by
    ext w
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (ι w) : ↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨h, w.2⟩, fun h => h.1⟩
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨⟨w, hw⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change w - (u + w) ∈ U
    have : w - (u + w) = -u := by abel
    rw [this]; exact U.neg_mem hu
  exact ⟨ψ, fun _ => rfl, hsurj, hker, iso_of_surjective ψ hsurj _ hker⟩

/-- Step 3. For the planes `z = 0` and `x = 0` in `K³` both quotients are `K`, by the
coordinate `z`. -/
theorem two_planes (U W : Submodule K (Fin 3 → K)) (hU : ∀ p, p ∈ U ↔ p 2 = 0)
    (hW : ∀ p, p ∈ W ↔ p 0 = 0) :
    U ⊔ W = ⊤ ∧ (∀ p, p ∈ U ⊓ W ↔ ∃ y : K, p = ![0, y, 0]) ∧
    (∃ e : (W ⧸ (U ⊓ W).comap W.subtype) ≃ₗ[K] K,
      ∀ w : W, e (Submodule.Quotient.mk w) = (w : Fin 3 → K) 2) ∧
    ∃ e : (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype) ≃ₗ[K] K,
      ∀ p : ↥(U ⊔ W), e (Submodule.Quotient.mk p) = (p : Fin 3 → K) 2 := by
  have hsum : U ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro p _
    refine Submodule.mem_sup.2 ⟨![p 0, p 1, 0], (hU _).2 rfl, ![0, 0, p 2], (hW _).2 rfl, ?_⟩
    ext i
    fin_cases i <;> simp
  let z : (Fin 3 → K) →ₗ[K] K := LinearMap.proj 2
  refine ⟨hsum, ?_, ?_, ?_⟩
  · intro p
    rw [Submodule.mem_inf, hU, hW]
    constructor
    · rintro ⟨h2, h0⟩
      refine ⟨p 1, ?_⟩
      ext i
      fin_cases i
      · exact h0
      · rfl
      · exact h2
    · rintro ⟨y, rfl⟩
      exact ⟨rfl, rfl⟩
  · refine iso_of_surjective (z ∘ₗ W.subtype) ?_ _ ?_
    · intro t
      exact ⟨⟨![0, 0, t], (hW _).2 rfl⟩, rfl⟩
    · ext w
      exact ⟨fun h => ⟨(hU _).2 h, w.2⟩, fun h => (hU _).1 h.1⟩
  · refine iso_of_surjective (z ∘ₗ (U ⊔ W).subtype) ?_ _ ?_
    · intro t
      exact ⟨⟨![0, 0, t], hsum ▸ Submodule.mem_top⟩, rfl⟩
    · ext p
      exact (hU _).symm

/-- `x.lin.spaces.quotient-twice.solution`. (a) `W / U` is a subspace of `V / U`, the kernel of
`v + U ↦ v + W`, and `(V / U) / (W / U) ≅ V / W`. (b) `w ↦ w + U` gives
`W / (U ∩ W) ≅ (U + W) / U`. (c) For the planes `z = 0` and `x = 0` both quotients in (b) are
isomorphic to `K` by the coordinate `z`. -/
theorem quotient_twice :
    (∀ U W : Submodule K V, U ≤ W →
      ∃ Q : Submodule K (V ⧸ U),
        (Q : Set (V ⧸ U)) = {q | ∃ w ∈ W, q = Submodule.Quotient.mk w} ∧
        ∃ φ : (V ⧸ U) →ₗ[K] V ⧸ W,
          (∀ v : V, φ (Submodule.Quotient.mk v) = Submodule.Quotient.mk v) ∧
          Function.Surjective φ ∧ LinearMap.ker φ = Q ∧
          ∃ e : ((V ⧸ U) ⧸ Q) ≃ₗ[K] V ⧸ W, ∀ v : V,
            e (Submodule.Quotient.mk (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v) ∧
    (∀ U W : Submodule K V,
      ∃ ψ : W →ₗ[K] (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype),
        (∀ w : W, ψ w = Submodule.Quotient.mk ⟨w, Submodule.mem_sup_right w.2⟩) ∧
        Function.Surjective ψ ∧ LinearMap.ker ψ = (U ⊓ W).comap W.subtype ∧
        ∃ e : (W ⧸ (U ⊓ W).comap W.subtype) ≃ₗ[K] (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype),
          ∀ w : W, e (Submodule.Quotient.mk w) =
            Submodule.Quotient.mk ⟨w, Submodule.mem_sup_right w.2⟩) ∧
    (∃ U W : Submodule K (Fin 3 → K), (∀ p, p ∈ U ↔ p 2 = 0) ∧ (∀ p, p ∈ W ↔ p 0 = 0) ∧
      U ⊔ W = ⊤ ∧ (∀ p, p ∈ U ⊓ W ↔ ∃ y : K, p = ![0, y, 0]) ∧
      (∃ e : (W ⧸ (U ⊓ W).comap W.subtype) ≃ₗ[K] K,
        ∀ w : W, e (Submodule.Quotient.mk w) = (w : Fin 3 → K) 2) ∧
      ∃ e : (↥(U ⊔ W) ⧸ U.comap (U ⊔ W).subtype) ≃ₗ[K] K,
        ∀ p : ↥(U ⊔ W), e (Submodule.Quotient.mk p) = (p : Fin 3 → K) 2) :=
  ⟨first_map, second_map, LinearMap.ker (LinearMap.proj 2), LinearMap.ker (LinearMap.proj 0),
    fun _ => Iff.rfl, fun _ => Iff.rfl, two_planes _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl)⟩

end Twice

end Arche.Lessons.First.L1Spaces.Forget
