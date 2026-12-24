import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Tactic

namespace Arche.Lessons.LieRings.Filtration

open scoped commutatorElement DirectSum
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Subgroups `G = G_1 ≥ G_2 ≥ ⋯` with `[G_i, G_j] ≤ G_{i+j}`. -/
structure Series (G : Type*) [Group G] where
  F : ℕ+ → Subgroup G
  one : F 1 = ⊤
  anti : ∀ i, F (i + 1) ≤ F i
  comm : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)

variable {G : Type*} [Group G] (S : Series G)

theorem one_le' (i : ℕ+) : 1 ≤ i := i.2

namespace Series

theorem le {i j : ℕ+} (h : i ≤ j) : S.F j ≤ S.F i := by
  induction j using PNat.recOn with
  | one => rw [le_antisymm h (one_le' i)]
  | succ j ih =>
    rcases h.eq_or_lt with e | l
    · rw [e]
    · exact (S.anti j).trans (ih (PNat.lt_add_one_iff.1 l))

theorem mem_comm {i j : ℕ+} {x y : G} (hx : x ∈ S.F i) (hy : y ∈ S.F j) : ⁅x, y⁆ ∈ S.F (i + j) :=
  S.comm i j (Subgroup.commutator_mem_commutator hx hy)

/-- Every `G_i` is normal: `x u x⁻¹ = [x, u] u`. -/
instance normal (i : ℕ+) : (S.F i).Normal := ⟨fun u hu x => by
  have h1 : ⁅x, u⁆ ∈ S.F (1 + i) := S.mem_comm (by rw [S.one]; trivial) hu
  have h2 := S.le (show i ≤ 1 + i by rw [add_comm]; exact (PNat.lt_add_right i 1).le) h1
  have : ⁅x, u⁆ * u = x * u * x⁻¹ := by rw [commutatorElement_def]; group
  rw [← this]; exact mul_mem h2 hu⟩

/-- The factor `L_i = G_i / G_{i+1}`, written additively. -/
def L (i : ℕ+) : Type _ := Additive (S.F i ⧸ (S.F (i + 1)).subgroupOf (S.F i))

/-- The class of `x ∈ G_i` in `L_i`. -/
def cls (i : ℕ+) (x : S.F i) : S.L i := Additive.ofMul (x : S.F i ⧸ (S.F (i + 1)).subgroupOf (S.F i))

/-- `L_i` is abelian, because `[G_i, G_i] ≤ G_{2i} ≤ G_{i+1}`. -/
instance (i : ℕ+) : AddCommGroup (S.L i) :=
  { (inferInstance : AddGroup (Additive (S.F i ⧸ (S.F (i + 1)).subgroupOf (S.F i)))) with
    add_comm := by
      intro a b
      change S.F i ⧸ (S.F (i + 1)).subgroupOf (S.F i) at a b
      induction a using QuotientGroup.induction_on with | H x =>
      induction b using QuotientGroup.induction_on with | H y =>
      refine congrArg Additive.ofMul (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_))
      have h := S.le (add_le_add_right (one_le' i) i)
        (S.mem_comm ((S.F i).inv_mem y.2) ((S.F i).inv_mem x.2))
      have e : ⁅(y : G)⁻¹, (x : G)⁻¹⁆ = ((x * y)⁻¹ * (y * x) : S.F i) := by
        rw [commutatorElement_def]; push_cast; group
      rwa [e] at h }

variable {S}
theorem cls_surj {i : ℕ+} (a : S.L i) : ∃ x, S.cls i x = a := QuotientGroup.mk_surjective a
theorem cls_mul {i : ℕ+} (x y : S.F i) : S.cls i (x * y) = S.cls i x + S.cls i y := rfl
theorem cls_eq {i : ℕ+} {x y : S.F i} : S.cls i x = S.cls i y ↔ (x : G)⁻¹ * y ∈ S.F (i + 1) :=
  QuotientGroup.eq.trans Subgroup.mem_subgroupOf
theorem cls_eq_zero {i : ℕ+} {x : S.F i} : S.cls i x = 0 ↔ (x : G) ∈ S.F (i + 1) :=
  (QuotientGroup.eq_one_iff _).trans Subgroup.mem_subgroupOf
theorem cls_one (i : ℕ+) : S.cls i 1 = 0 := rfl

/-- A map on `G_i` that is additive and trivial on `G_{i+1}` factors through `L_i`. -/
def lift {i : ℕ+} {A : Type*} [AddCommGroup A] (f : S.F i → A) (hm : ∀ x y, f (x * y) = f x + f y)
    (h0 : ∀ x : S.F i, (x : G) ∈ S.F (i + 1) → f x = 0) : S.L i →+ A :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift ((S.F (i + 1)).subgroupOf (S.F i))
    (MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x)) fun x y => congrArg _ (hm x y))
    fun x hx => MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd (h0 x hx)))

theorem lift_cls {i : ℕ+} {A : Type*} [AddCommGroup A] (f : S.F i → A) (hm h0) (x : S.F i) :
    lift f hm h0 (S.cls i x) = f x := rfl

/-! ### Step 1 -/

/-- The class of `[x, y]` in `L_{i+j}`. -/
def c {i j : ℕ+} (x : S.F i) (y : S.F j) : S.L (i + j) := S.cls (i + j) ⟨⁅(x : G), (y : G)⁆, S.mem_comm x.2 y.2⟩

/-- `[xx', y] = ˣ[x', y] · [x, y]`, and conjugation by `x` does nothing modulo `G_{i+j+1}`. -/
theorem c_mul_left {i j : ℕ+} (x x' : S.F i) (y : S.F j) : c (x * x') y = c x y + c x' y := by
  refine Eq.trans ?_ (add_comm (c x' y) (c x y))
  rw [c, c, c, ← cls_mul, cls_eq]
  have h : ⁅(x : G), ⁅(x' : G), (y : G)⁆⁆ ∈ S.F (i + j + 1) := by
    have := S.mem_comm x.2 (S.mem_comm x'.2 y.2)
    refine S.le ?_ this
    rw [add_comm i (i + j)]; exact add_le_add_right (one_le' i) _
  have h := (inferInstance : (S.F (i + j + 1)).Normal).conj_mem _ (inv_mem h) (⁅(x : G), (y : G)⁆⁻¹ * ⁅(x' : G), (y : G)⁆⁻¹)
  have h' : ⁅(x : G) * x', (y : G)⁆ = ⁅(x : G), ⁅(x' : G), (y : G)⁆⁆ * ⁅(x' : G), (y : G)⁆ * ⁅(x : G), (y : G)⁆ := by
    simp only [commutatorElement_def]; group
  push_cast
  rw [h']
  convert h using 1
  group

theorem c_swap {i j : ℕ+} (x : S.F i) (y : S.F j) :
    S.cls (i + j) ⟨⁅(y : G), (x : G)⁆, by rw [add_comm]; exact S.mem_comm y.2 x.2⟩ = -c x y := by
  rw [eq_neg_iff_add_eq_zero, c, ← cls_mul, ← cls_one]
  congr 1
  exact Subtype.ext (by simp only [commutatorElement_def]; push_cast; group)

/-- The same in the second argument, by `[y, x] = [x, y]⁻¹`. -/
theorem c_mul_right {i j : ℕ+} (x : S.F i) (y y' : S.F j) : c x (y * y') = c x y + c x y' := by
  have key (a b : S.F j) (z : S.F i) : ⁅(a * b : G), (z : G)⁆⁻¹ = ⁅(z : G), (a * b : G)⁆ := by simp
  have e := c_mul_left (S := S) y y' x
  have e' := congrArg Neg.neg e
  have back (z : S.F j) : c x z = -S.cls (i + j) ⟨⁅(z : G), (x : G)⁆, by
      rw [add_comm]; exact S.mem_comm z.2 x.2⟩ := by rw [c_swap, neg_neg]
  rw [back, back, back, ← neg_add]
  congr 1
  have hc : i + j = j + i := add_comm i j
  have tr (k : ℕ+) (h : k = j + i) (a b d : G) (ha : a ∈ S.F k) (hb : b ∈ S.F k) (hd : d ∈ S.F k)
      (H : S.cls (j + i) ⟨a, h ▸ ha⟩ = S.cls (j + i) ⟨b, h ▸ hb⟩ + S.cls (j + i) ⟨d, h ▸ hd⟩) :
      S.cls k ⟨a, ha⟩ = S.cls k ⟨b, hb⟩ + S.cls k ⟨d, hd⟩ := by subst h; exact H
  exact tr _ hc _ _ _ _ _ _ e

/-- The bilinear map `L_i × L_j → L_{i+j}`. -/
def br (i j : ℕ+) : S.L i →+ S.L j →+ S.L (i + j) :=
  lift (fun x => lift (fun y => c x y) (c_mul_right x) (fun y hy => cls_eq_zero.2 (by
      have := S.mem_comm x.2 hy; rwa [← add_assoc] at this)))
    (fun x x' => AddMonoidHom.ext fun b => by
      obtain ⟨y, rfl⟩ := cls_surj b; exact c_mul_left x x' y)
    (fun x hx => AddMonoidHom.ext fun b => by
      obtain ⟨y, rfl⟩ := cls_surj b
      refine cls_eq_zero.2 ?_
      have := S.mem_comm hx y.2
      rwa [add_right_comm] at this)

theorem br_cls {i j : ℕ+} (x : S.F i) (y : S.F j) : br i j (S.cls i x) (S.cls j y) = c x y := rfl

variable (S)
/-- `L = ⨁ L_i`. -/
abbrev Total : Type _ := ⨁ i, S.L i

variable {S}
/-- The class of `x ∈ G_i` as an element of `L`. -/
def e (i : ℕ+) (x : G) (h : x ∈ S.F i) : S.Total := DirectSum.of S.L i (S.cls i ⟨x, h⟩)

theorem e_congr {i j : ℕ+} (h : i = j) {x y : G} (e' : x = y) (hx : x ∈ S.F i) (hy : y ∈ S.F j) :
    e i x hx = e j y hy := by subst h; subst e'; rfl

theorem e_mul {i : ℕ+} {x y : G} (hx : x ∈ S.F i) (hy : y ∈ S.F i) :
    e i (x * y) (mul_mem hx hy) = e i x hx + e i y hy := by
  rw [e, e, e, ← map_add]; rfl

theorem e_eq {i : ℕ+} {x y : G} (hx : x ∈ S.F i) (hy : y ∈ S.F i) (h : x⁻¹ * y ∈ S.F (i + 1)) :
    e i x hx = e i y hy := congrArg _ (cls_eq.2 h)

/-- The classes generate `L`. -/
theorem induction {p : S.Total → Prop} (h0 : p 0) (ha : ∀ a b, p a → p b → p (a + b))
    (he : ∀ i x h, p (e i x h)) (a : S.Total) : p a := by
  induction a using DirectSum.induction_on with
  | zero => exact h0
  | of i a => obtain ⟨x, rfl⟩ := cls_surj a; exact he i x x.2
  | add a b h k => exact ha _ _ h k

/-- The bilinear extension to `L`. -/
def B : S.Total →+ S.Total →+ S.Total :=
  DirectSum.toAddMonoid fun i => AddMonoidHom.flip (DirectSum.toAddMonoid fun j =>
    AddMonoidHom.flip ((AddMonoidHom.compHom (DirectSum.of S.L (i + j))).comp (br i j)))

theorem B_e {i j : ℕ+} {x y : G} (hx : x ∈ S.F i) (hy : y ∈ S.F j) :
    B (e i x hx) (e j y hy) = e (i + j) ⁅x, y⁆ (S.mem_comm hx hy) := by
  rw [B, e, e, DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, DirectSum.toAddMonoid_of]; rfl

/-- Two bilinear maps that agree on the classes agree. -/
theorem bilinear_ext {B' B'' : S.Total →+ S.Total →+ S.Total}
    (h : ∀ i j x y hx hy, B' (e i x hx) (e j y hy) = B'' (e i x hx) (e j y hy)) : B' = B'' := by
  refine AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => ?_
  induction a using induction with
  | h0 => simp
  | ha a a' h h' => rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, h']
  | he i x hx =>
    induction b using induction with
    | h0 => simp
    | ha a a' h h' => rw [map_add, map_add, h, h']
    | he j y hy => exact h i j x y hx hy

/-! ### Step 2 -/
theorem B_swap (a b : S.Total) : B a b + B b a = 0 := by
  induction a using induction with
  | h0 => simp
  | ha a a' h h' =>
    rw [map_add, map_add, AddMonoidHom.add_apply, add_add_add_comm, h, h', add_zero]
  | he i x hx =>
    induction b using induction with
    | h0 => simp
    | ha a a' h h' =>
      rw [map_add, map_add, AddMonoidHom.add_apply, add_add_add_comm, h, h', add_zero]
    | he j y hy =>
      have hm : ⁅y, x⁆ ∈ S.F (i + j) := by rw [add_comm]; exact S.mem_comm hy hx
      rw [B_e, B_e, e_congr (add_comm j i) rfl (S.mem_comm hy hx) hm, ← e_mul]
      rw [e, show (⟨⁅x, y⁆ * ⁅y, x⁆, _⟩ : S.F (i + j)) = 1 from Subtype.ext (by
        simp only [commutatorElement_def]; push_cast; group), cls_one, map_zero]

/-- `[a, a] = 0`: the squares of the components vanish, and the mixed terms cancel. -/
theorem B_self (a : S.Total) : B a a = 0 := by
  induction a using induction with
  | h0 => simp
  | ha a b h k =>
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, k, zero_add, add_zero,
      B_swap]
  | he i x hx =>
    rw [B_e, e, show (⟨⁅x, x⁆, _⟩ : S.F (i + i)) = 1 from Subtype.ext (commutatorElement_self x),
      cls_one, map_zero]

/-! ### Step 3 -/

/-- The comparison of the two ways to write the action of `xy` on `u`, modulo `G_{n+1}` with
`n = i + j + k`: `[x,[y,u]] ≡ [y,[x,u]] [[x,y],u]`. -/
theorem two_ways {i j k : ℕ+} {x y u : G} (hx : x ∈ S.F i) (hy : y ∈ S.F j) (hu : u ∈ S.F k) :
    ⁅x, ⁅y, u⁆⁆⁻¹ * (⁅y, ⁅x, u⁆⁆ * ⁅⁅x, y⁆, u⁆) ∈ S.F (i + j + k + 1) := by
  let N := S.F (i + j + k + 1)
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have ker {g : G} : π g = 1 ↔ g ∈ N := QuotientGroup.eq_one_iff g
  -- elements of `G_a` and `G_b` with `a + b > n` commute modulo `G_{n+1}`
  have com {a b : ℕ+} (h : i + j + k + 1 ≤ a + b) {g g' : G} (hg : g ∈ S.F a) (hg' : g' ∈ S.F b) :
      Commute (π g) (π g') := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ker]
    exact S.le h (S.mem_comm hg hg')
  have b1 (a : ℕ+) : (1 : ℕ) ≤ a := a.pos
  have mA : ⁅x, ⁅y, u⁆⁆ ∈ S.F (i + (j + k)) := S.mem_comm hx (S.mem_comm hy hu)
  have mB : ⁅y, ⁅x, u⁆⁆ ∈ S.F (j + (i + k)) := S.mem_comm hy (S.mem_comm hx hu)
  have mc : ⁅x, y⁆ ∈ S.F (i + j) := S.mem_comm hx hy
  have ms : ⁅y, u⁆ ∈ S.F (j + k) := S.mem_comm hy hu
  have mt : ⁅x, u⁆ ∈ S.F (i + k) := S.mem_comm hx hu
  have mD : ⁅⁅x, y⁆, u⁆ ∈ S.F (i + j + k) := S.mem_comm mc hu
  have num {a b : ℕ+} (h : (i + j + k + 1 : ℕ) ≤ a + b) : i + j + k + 1 ≤ a + b := by
    rw [← PNat.coe_le_coe]; push_cast; exact h
  have := b1 i; have := b1 j; have := b1 k
  have cBc : Commute (π ⁅x, y⁆) (π ⁅y, ⁅x, u⁆⁆) := com (num (by push_cast; omega)) mc mB
  have cBD : Commute (π ⁅y, ⁅x, u⁆⁆) (π ⁅⁅x, y⁆, u⁆) := com (num (by push_cast; omega)) mB mD
  have cct : Commute (π ⁅x, y⁆) (π ⁅x, u⁆) := com (num (by push_cast; omega)) mc mt
  have ccs : Commute (π ⁅x, y⁆) (π ⁅y, u⁆) := com (num (by push_cast; omega)) mc ms
  have cst : Commute (π ⁅y, u⁆) (π ⁅x, u⁆) := com (num (by push_cast; omega)) ms mt
  have cDt : Commute (π ⁅⁅x, y⁆, u⁆) (π ⁅x, u⁆) := com (num (by push_cast; omega)) mD mt
  have cDs : Commute (π ⁅⁅x, y⁆, u⁆) (π ⁅y, u⁆) := com (num (by push_cast; omega)) mD ms
  -- first way
  have first : x * y * u * (x * y)⁻¹ = ⁅x, ⁅y, u⁆⁆ * ⁅y, u⁆ * ⁅x, u⁆ * u := by
    simp only [commutatorElement_def]; group
  -- second way, with `xy = c yx`
  have second : x * y * u * (x * y)⁻¹ =
      ⁅x, y⁆ * (⁅y, ⁅x, u⁆⁆ * ⁅x, u⁆ * ⁅y, u⁆ * u) * ⁅x, y⁆⁻¹ := by
    simp only [commutatorElement_def]; group
  have last : ⁅x, y⁆ * u * ⁅x, y⁆⁻¹ = ⁅⁅x, y⁆, u⁆ * u := by
    simp only [commutatorElement_def]; group
  have cancel : π (⁅x, ⁅y, u⁆⁆ * ⁅y, u⁆ * ⁅x, u⁆ * u) =
      π (⁅y, ⁅x, u⁆⁆ * ⁅x, u⁆ * ⁅y, u⁆ * (⁅⁅x, y⁆, u⁆ * u)) := by
    rw [← first, second, ← last]
    have cc : Commute (π ⁅x, y⁆) (π (⁅y, ⁅x, u⁆⁆ * ⁅x, u⁆ * ⁅y, u⁆)) := by
      rw [map_mul, map_mul]; exact (cBc.mul_right cct).mul_right ccs
    calc _ = π ⁅x, y⁆ * π (⁅y, ⁅x, u⁆⁆ * ⁅x, u⁆ * ⁅y, u⁆) * π (u * ⁅x, y⁆⁻¹) := by
          rw [← map_mul, ← map_mul]; congr 1; group
      _ = π (⁅y, ⁅x, u⁆⁆ * ⁅x, u⁆ * ⁅y, u⁆) * π ⁅x, y⁆ * π (u * ⁅x, y⁆⁻¹) := by rw [cc.eq]
      _ = _ := by rw [← map_mul, ← map_mul]; congr 1; group
  refine ker.1 ?_
  rw [map_mul, map_inv, inv_mul_eq_one, map_mul]
  simp only [map_mul] at cancel
  have h2 : π ⁅x, ⁅y, u⁆⁆ * (π ⁅y, u⁆ * π ⁅x, u⁆ * π u) =
      π ⁅y, ⁅x, u⁆⁆ * π ⁅⁅x, y⁆, u⁆ * (π ⁅y, u⁆ * π ⁅x, u⁆ * π u) := by
    calc _ = π ⁅x, ⁅y, u⁆⁆ * π ⁅y, u⁆ * π ⁅x, u⁆ * π u := by simp only [mul_assoc]
      _ = π ⁅y, ⁅x, u⁆⁆ * (π ⁅x, u⁆ * π ⁅y, u⁆ * π ⁅⁅x, y⁆, u⁆) * π u := by
        rw [cancel]; simp only [mul_assoc]
      _ = π ⁅y, ⁅x, u⁆⁆ * (π ⁅⁅x, y⁆, u⁆ * (π ⁅y, u⁆ * π ⁅x, u⁆)) * π u := by
        rw [← (cDt.mul_right cDs).eq, cst.eq]
      _ = _ := by simp only [mul_assoc]
  exact mul_right_cancel h2

/-- `[a, [b, d]] = [b, [a, d]] + [[a, b], d]`. -/
theorem B_leibniz (a b d : S.Total) : B a (B b d) = B b (B a d) + B (B a b) d := by
  induction a using induction with
  | h0 => simp
  | ha a a' h h' =>
    simp only [map_add, AddMonoidHom.add_apply] at *; rw [h, h']; abel
  | he i x hx =>
  induction b using induction with
  | h0 => simp
  | ha a a' h h' =>
    simp only [map_add, AddMonoidHom.add_apply] at *; rw [h, h']; abel
  | he j y hy =>
  induction d using induction with
  | h0 => simp
  | ha a a' h h' =>
    simp only [map_add] at *; rw [h, h']; abel
  | he k u hu =>
    simp only [B_e]
    have h1 : i + (j + k) = i + j + k := (add_assoc _ _ _).symm
    have h2 : j + (i + k) = i + j + k := by rw [← add_assoc, add_comm j i]
    have mA := S.mem_comm hx (S.mem_comm hy hu)
    have mB := S.mem_comm hy (S.mem_comm hx hu)
    rw [e_congr h1 rfl mA (h1 ▸ mA), e_congr h2 rfl mB (h2 ▸ mB), ← e_mul]
    exact e_eq _ _ (two_ways hx hy hu)

variable (S)
/-- The Lie ring of the series. -/
@[reducible] def lieRing : LieRing S.Total :=
  { (inferInstance : AddCommGroup S.Total) with
    bracket := fun a b => B a b
    add_lie := fun a b d => by change B (a + b) d = _; rw [map_add]; rfl
    lie_add := fun a b d => (B a).map_add b d
    lie_self := B_self
    leibniz_lie := fun a b d => by change B a (B b d) = B (B a b) d + B b (B a d); rw [B_leibniz, add_comm] }

end Series

/-! ### Step 4: the lower central series -/

/-- `γ_1(G) = G` and `γ_{i+1}(G) = [γ_i(G), G]`; Mathlib numbers this series from `0`. -/
abbrev γ (G : Type*) [Group G] (i : ℕ+) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries (i.natPred)

theorem γ_succ (i : ℕ+) : γ G (i + 1) = ⁅γ G i, (⊤ : Subgroup G)⁆ := by
  have : (i + 1).natPred = i.natPred + 1 := by
    have := i.pos
    simp only [PNat.natPred, PNat.add_coe, PNat.one_coe]; omega
  rw [γ, this]; rfl

/-- The three subgroups lemma modulo a normal subgroup. -/
theorem rotate {H₁ H₂ H₃ N : Subgroup G} [N.Normal] (h1 : ⁅⁅H₂, H₃⁆, H₁⁆ ≤ N)
    (h2 : ⁅⁅H₃, H₁⁆, H₂⁆ ≤ N) : ⁅⁅H₁, H₂⁆, H₃⁆ ≤ N := by
  have key {H : Subgroup G} : H ≤ N ↔ H.map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [key, Subgroup.map_commutator, Subgroup.map_commutator] at *
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

theorem commutator_γ (n : ℕ) : ∀ i : ℕ, ⁅(⊤ : Subgroup G).lowerCentralSeries i,
    (⊤ : Subgroup G).lowerCentralSeries n⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries (i + n + 1) := by
  induction n with
  | zero => exact fun i => le_rfl
  | succ n ih =>
    intro i
    rw [Subgroup.commutator_comm]
    refine rotate ?_ ?_
    · rw [Subgroup.commutator_comm ⊤]
      refine (ih (i + 1)).trans (le_of_eq ?_)
      congr 1; omega
    · exact Subgroup.commutator_mono (ih i) le_rfl

/-- The lower central series is a series as in the theorem. -/
def lower (G : Type*) [Group G] : Series G where
  F := γ G
  one := rfl
  anti i := by rw [γ_succ]; exact Subgroup.commutator_le_left _ _
  comm i j := by
    refine (commutator_γ _ _).trans (le_of_eq ?_)
    have := i.pos; have := j.pos
    have : (i + j).natPred = i.natPred + j.natPred + 1 := by
      simp only [PNat.natPred, PNat.add_coe]; omega
    rw [γ, this]

/-- **`grp.nilpotent.lie-ring.proof`.** -/
theorem lieRing_of_series :
    -- every `G_i` is normal, and the factors are abelian (they carry the structure of `L`)
    (∀ i, (S.F i).Normal ∧ ∀ x y : S.F i, S.cls i (x * y) = S.cls i (y * x)) ∧
    -- (a)
    (∃! B : S.Total →+ S.Total →+ S.Total, ∀ (i j : ℕ+) (x : S.F i) (y : S.F j),
      B (DirectSum.of S.L i (S.cls i x)) (DirectSum.of S.L j (S.cls j y)) =
        DirectSum.of S.L (i + j) (S.cls (i + j) ⟨⁅(x : G), (y : G)⁆, S.mem_comm x.2 y.2⟩)) ∧
    -- (b)
    (∀ B : S.Total →+ S.Total →+ S.Total, (∀ (i j : ℕ+) (x : S.F i) (y : S.F j),
      B (DirectSum.of S.L i (S.cls i x)) (DirectSum.of S.L j (S.cls j y)) =
        DirectSum.of S.L (i + j) (S.cls (i + j) ⟨⁅(x : G), (y : G)⁆, S.mem_comm x.2 y.2⟩)) →
      (∀ a, B a a = 0) ∧ ∀ a b c, B a (B b c) + B b (B c a) + B c (B a b) = 0) ∧
    -- (c)
    (letI := (lower G).lieRing;
      (lower G).F 1 = ⊤ ∧ (lower G).F 2 = commutator G ∧
      LieSubalgebra.lieSpan ℤ (lower G).Total (Set.range (DirectSum.of (lower G).L 1)) = ⊤ ∧
      (Group.IsNilpotent G → ∃ n : ℕ+, ∀ i ≥ n, ∀ a : (lower G).L i, a = 0)) := by
  have uniq (B' : S.Total →+ S.Total →+ S.Total) (h : ∀ (i j : ℕ+) (x : S.F i) (y : S.F j),
      B' (DirectSum.of S.L i (S.cls i x)) (DirectSum.of S.L j (S.cls j y)) =
        DirectSum.of S.L (i + j) (S.cls (i + j) ⟨⁅(x : G), (y : G)⁆, S.mem_comm x.2 y.2⟩)) :
      B' = Series.B := Series.bilinear_ext fun i j x y hx hy => by
    rw [Series.B_e]; exact h i j ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨fun i => ⟨S.normal i, fun x y => by rw [Series.cls_mul, Series.cls_mul, add_comm]⟩,
    ⟨Series.B, fun i j x y => Series.B_e x.2 y.2, uniq⟩, fun B h => ?_, ?_⟩
  · rw [uniq B h]
    refine ⟨Series.B_self, fun a b c => ?_⟩
    have sw (a b : S.Total) : Series.B a b = -Series.B b a := eq_neg_of_add_eq_zero_left (Series.B_swap a b)
    rw [Series.B_leibniz, sw c a, map_neg, sw c (Series.B a b)]; abel
  let _ := (lower G).lieRing
  refine ⟨rfl, ?_, ?_, fun hn => ?_⟩
  · exact (γ_succ (G := G) 1).trans rfl
  · let T := LieSubalgebra.lieSpan ℤ (lower G).Total (Set.range (DirectSum.of (lower G).L 1))
    -- by induction all `L_i` lie in the Lie ring generated by `L_1`
    have key (i : ℕ+) : ∀ (x : G) (h : x ∈ (lower G).F i), Series.e i x h ∈ T := by
      induction i using PNat.recOn with
      | one => exact fun x h => LieSubalgebra.subset_lieSpan ⟨_, rfl⟩
      | succ i ih =>
        intro x h
        have h' : x ∈ ⁅γ G i, (⊤ : Subgroup G)⁆ := by rw [← γ_succ]; exact h
        have ge : ∀ (x : G) (_ : x ∈ ⁅γ G i, (⊤ : Subgroup G)⁆), ∃ h, Series.e (i + 1) x h ∈ T := by
          intro x hx
          rw [Subgroup.commutator_def] at hx
          induction hx using Subgroup.closure_induction with
          | mem z hz =>
            obtain ⟨u, hu, y, hy, rfl⟩ := hz
            refine ⟨(lower G).mem_comm (i := i) (j := 1) hu hy, ?_⟩
            rw [← Series.B_e (S := lower G) (i := i) (j := 1) hu hy]
            exact T.lie_mem (ih u hu) (LieSubalgebra.subset_lieSpan ⟨_, rfl⟩)
          | one =>
            refine ⟨one_mem _, ?_⟩
            have : Series.e (S := lower G) (i + 1) 1 (one_mem _) = 0 := map_zero (DirectSum.of _ _)
            rw [this]; exact T.zero_mem
          | mul a b _ _ iha ihb =>
            obtain ⟨h1, m1⟩ := iha
            obtain ⟨h2, m2⟩ := ihb
            exact ⟨mul_mem h1 h2, by rw [Series.e_mul h1 h2]; exact T.add_mem m1 m2⟩
          | inv a _ iha =>
            obtain ⟨h1, m1⟩ := iha
            refine ⟨inv_mem h1, ?_⟩
            have : Series.e (S := lower G) (i + 1) a⁻¹ (inv_mem h1) = -Series.e (i + 1) a h1 :=
              map_neg (DirectSum.of (lower G).L (i + 1)) ((lower G).cls (i + 1) ⟨a, h1⟩)
            rw [this]; exact neg_mem m1
        exact (ge x h').2
    refine top_unique fun a _ => ?_
    induction a using Series.induction with
    | h0 => exact T.zero_mem
    | ha a b h k => exact T.add_mem (h trivial) (k trivial)
    | he i x h => exact key i x h
  · obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 hn
    refine ⟨n.succPNat, fun i hi a => ?_⟩
    obtain ⟨x, rfl⟩ := Series.cls_surj a
    have : (x : G) ∈ (⊤ : Subgroup G).lowerCentralSeries n :=
      Subgroup.lowerCentralSeries_antitone _ (show n ≤ i.natPred by
        have : n + 1 ≤ (i : ℕ) := hi
        simp only [PNat.natPred]; omega) x.2
    rw [hn, Subgroup.mem_bot] at this
    rw [show x = 1 from Subtype.ext this, Series.cls_one]

end
end Arche.Lessons.LieRings.Filtration
