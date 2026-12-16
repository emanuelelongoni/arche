import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! M086. Two lists on the same free group. False selects P, true selects Q.
The multiplicative wrapper on integer coordinates lets us compose group maps directly. -/

namespace Arche.WordCounts

open Multiplicative

abbrev F := FreeGroup Bool
def x : F := FreeGroup.of false
def y : F := FreeGroup.of true
def r := x ^ 2 * y ^ 2
def c := x * y * x⁻¹ * y⁻¹
def extra (b : Bool) := if b then r ^ 2 * c else r ^ 2
def rels (b : Bool) : Set F := {r, extra b}
abbrev G (b : Bool) := PresentedGroup (rels b)

variable (b : Bool) {H : Type*} [Group H]

theorem tryPair (a d : H) : ∃! f : F →* H, f x = a ∧ f y = d := by
  refine ⟨FreeGroup.lift (fun t => if t then d else a), by simp [x, y], ?_⟩
  intro g h
  apply FreeGroup.ext_hom
  intro t
  cases t
  · simpa [x] using h.1
  · simpa [y] using h.2

theorem normal (f : F →* H) :
    f r = 1 ∧ f (extra b) = 1 ↔ Subgroup.normalClosure (rels b) ≤ f.ker := by
  constructor
  · intro h
    apply Subgroup.normalClosure_le_normal
    simpa [rels, Set.insert_subset_iff, MonoidHom.mem_ker] using h
  · intro h
    exact ⟨h (Subgroup.subset_normalClosure (by simp [rels])),
           h (Subgroup.subset_normalClosure (by simp [rels]))⟩

theorem descend (f : F →* H) :
    (f r = 1 ∧ f (extra b) = 1) ↔
      ∃! g : G b →* H, g.comp (PresentedGroup.mk (rels b)) = f := by
  constructor
  · intro h
    have kill := (normal b f).mp h
    refine ⟨QuotientGroup.lift _ f (fun _ hw => kill hw), rfl, ?_⟩
    intro g hg
    apply MonoidHom.ext
    intro w
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ w
    exact DFunLike.congr_fun hg v
  · rintro ⟨g, hg, _⟩
    rw [← hg]
    have kills (w) (hw : w ∈ rels b) : g (PresentedGroup.mk (rels b) w) = 1 := by
      rw [PresentedGroup.one_of_mem hw, map_one]
    exact ⟨kills _ (by simp [rels]), kills _ (by simp [rels])⟩

theorem cancelCommutator (f : F →* H) :
    f c = 1 ↔ f x * f y = f y * f x := by
  rw [c, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

theorem cancel (f : F →* H) (hr : f r = 1) :
    f (extra false) = 1 ∧ f (extra true) = f c ∧
    (f c = 1 ↔ f x * f y = f y * f x) := by
  simp only [extra, Bool.false_eq_true, ite_false, ite_true, map_pow, map_mul, hr,
    one_pow, one_mul, true_and]
  exact cancelCommutator f

-- The printed labels 1, 2, 3 are the indices 0, 1, 2 here.
abbrev S := Equiv.Perm (Fin 3)
def a : S := Equiv.swap 0 1
def d : S := Equiv.swap 1 2
def probe : F →* S := FreeGroup.lift (fun t => if t then d else a)

theorem swaps :
    probe x = a ∧ probe y = d ∧ a ^ 2 = 1 ∧ d ^ 2 = 1 ∧
    d⁻¹ 0 = 0 ∧ a⁻¹ 0 = 1 ∧ d 1 = 2 ∧ a 2 = 2 ∧
    probe r = 1 ∧ probe (extra false) = 1 ∧ probe (extra true) 0 = 2 := by
  have hx : probe x = a := by simp [probe, x]
  have hy : probe y = d := by simp [probe, y]
  have ha : a ^ 2 = 1 := by decide
  have hd : d ^ 2 = 1 := by decide
  have hr : probe r = 1 := by rw [r, map_mul, map_pow, map_pow, hx, hy, ha, hd, one_mul]
  obtain ⟨hp, hq, _⟩ := cancel probe hr
  refine ⟨hx, hy, ha, hd, by decide, by decide, by decide, by decide, hr, hp, ?_⟩
  rw [hq, c, map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy]
  decide

theorem different :
    extra true ∈ Subgroup.normalClosure (rels true) ∧
    extra true ∉ Subgroup.normalClosure (rels false) := by
  obtain ⟨_, _, _, _, _, _, _, _, hr, hp, hq⟩ := swaps
  refine ⟨Subgroup.subset_normalClosure (by simp [rels]), fun hw => ?_⟩
  have h : probe (extra true) = 1 := (normal false probe).mp ⟨hr, hp⟩ hw
  rw [h] at hq
  exact (by decide : (0 : Fin 3) ≠ 2) hq

abbrev Pair := Multiplicative (ℤ × ℤ)
abbrev Output := Multiplicative (ZMod 2 × ℤ)

def counts : F →* Pair :=
  FreeGroup.lift (fun t => if t then ofAdd (0, 1) else ofAdd (1, 0))

theorem axes : counts x = ofAdd (1, 0) ∧ counts y = ofAdd (0, 1) := by
  simp [counts, x, y]

theorem realise (i j : ℤ) : counts (x ^ i * y ^ j) = ofAdd (i, j) := by
  rw [map_mul, map_zpow, map_zpow, axes.1, axes.2]
  apply toAdd.injective
  simp [Prod.smul_mk]

variable {A : Type*} [CommGroup A]

def evaluate (u v : A) : Pair →* A where
  toFun p := u ^ p.toAdd.1 * v ^ p.toAdd.2
  map_one' := by simp
  map_mul' := by
    intro p t
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    ac_rfl

theorem viaCounts (f : F →* A) : (evaluate (f x) (f y)).comp counts = f := by
  apply FreeGroup.ext_hom
  intro t
  cases t
  · change evaluate (f x) (f y) (counts x) = f x
    simp [axes.1, evaluate]
  · change evaluate (f x) (f y) (counts y) = f y
    simp [axes.2, evaluate]

theorem invisible (f : F →* A) : f c = 1 := by
  rw [c, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (f x), mul_inv_cancel,
    one_mul, mul_inv_cancel]

theorem rows : counts r = ofAdd (2, 2) ∧ counts (extra b) = ofAdd (4, 4) := by
  have hr : counts r = ofAdd (2, 2) := by
    rw [r, map_mul, map_pow, map_pow, axes.1, axes.2]
    rfl
  refine ⟨hr, ?_⟩
  cases b <;> simp only [extra, Bool.false_eq_true, ite_false, ite_true, map_mul, map_pow,
    invisible, mul_one, hr] <;> rfl

theorem allowed (f : F →* A) :
    (∃! g : G b →* A, g.comp (PresentedGroup.mk (rels b)) = f) ↔
      (f x * f y) ^ 2 = 1 := by
  rw [← descend b f, mul_pow, ← map_pow, ← map_pow, ← map_mul]
  change (f r = 1 ∧ _) ↔ f r = 1
  refine ⟨And.left, fun hr => ⟨hr, ?_⟩⟩
  cases b
  · exact (cancel f hr).1
  · exact (cancel f hr).2.1.trans (invisible f)

-- Integer rows. P changes the two formal relation labels.
-- Q sends old generator coordinates to coordinates in (x+y, y).
abbrev M := Matrix (Fin 2) (Fin 2) ℤ
def matrix : M := !![2, 2; 4, 4]
def P : M := !![1, 0; -2, 1]
def Q : M := !![1, -1; 0, 1]

theorem reduction :
    P * matrix = !![2, 2; 0, 0] ∧ P * matrix * Q = !![2, 0; 0, 0] ∧
    P * !![1, 0; 2, 1] = 1 ∧ !![1, 0; 2, 1] * P = 1 ∧
    Q * !![1, 1; 0, 1] = 1 ∧ !![1, 1; 0, 1] * Q = 1 := by
  repeat' apply And.intro
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem basis (i j : ℤ) :
    (i, j - i) = (i, j) + (0, -i) ∧
    i • ((1, 1) : ℤ × ℤ) + (j-i) • ((0, 1) : ℤ × ℤ) = (i,j) ∧
    (∀ m n : ℤ, m • ((1, 1) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ) = (i,j) →
      m = i ∧ n = j-i) := by
  simp [Prod.smul_mk, Prod.mk_add_mk, sub_eq_add_neg]
  intros
  omega

def encode : Pair →* Output :=
  AddMonoidHom.toMultiplicative {
    toFun := fun p : ℤ × ℤ => ((p.1 : ZMod 2), p.2 - p.1)
    map_zero' := by simp
    map_add' := by
      intro p t
      ext <;> simp
      abel
  }

theorem kernel (i j : ℤ) : encode (ofAdd (i, j)) = 1 ↔ ∃ k : ℤ, i = 2*k ∧ j = 2*k := by
  change ((i : ZMod 2), j - i) = ((0, 0) : ZMod 2 × ℤ) ↔ _
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero]
  norm_num
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    exact ⟨k, hk, hk⟩
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨dvd_mul_right _ _, rfl⟩

theorem kills :
    Subgroup.normalClosure (rels b) ≤ (encode.comp counts).ker := by
  apply (normal b _).mp
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, (rows b).1, (rows b).2, kernel, kernel]
  exact ⟨⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩⟩

theorem multiples (k : ℤ) : counts (r ^ k) = ofAdd (2*k, 2*k) := by
  rw [map_zpow, (rows false).1]
  apply toAdd.injective
  simp [Prod.smul_mk, mul_comm]

theorem image (i j : ℤ) :
    (∃ w ∈ Subgroup.normalClosure (rels b), counts w = ofAdd (i,j)) ↔
    ∃ k : ℤ, i = 2*k ∧ j = 2*k := by
  constructor
  · rintro ⟨w, hw, eq⟩
    apply (kernel i j).mp
    rw [← eq]
    exact kills b hw
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨r ^ k, Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (by simp [rels])) k,
      multiples k⟩

def q : G b →* Output :=
  QuotientGroup.lift _ (encode.comp counts) (fun _ hw => kills b hw)

theorem projection (w : F) :
    q b (PresentedGroup.mk (rels b) w) = encode (counts w) := rfl

theorem onto : Function.Surjective encode := by
  intro p
  let i := (p.toAdd.1.cast : ℤ)
  refine ⟨ofAdd (i, p.toAdd.2 + i), ?_⟩
  apply toAdd.injective
  change ((i : ZMod 2), p.toAdd.2 + i - i) = p.toAdd
  rw [add_sub_cancel_right, ZMod.intCast_zmod_cast]

theorem coordinates : Function.Surjective (q b) ∧
    q b (PresentedGroup.of false) = ofAdd (1, -1) ∧
    q b (PresentedGroup.of true) = ofAdd (0, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    obtain ⟨v, rfl⟩ := onto p
    refine ⟨PresentedGroup.mk (rels b) (x ^ v.toAdd.1 * y ^ v.toAdd.2), ?_⟩
    rw [projection, realise]
    rfl
  · change encode (counts x) = _
    rw [axes.1]
    change ofAdd (((1 : ℤ) : ZMod 2), (0:ℤ) - 1) = _
    simp
  · change encode (counts y) = _
    rw [axes.2]
    change ofAdd (((0 : ℤ) : ZMod 2), (1:ℤ) - 0) = _
    simp

theorem respects (f : G b →* A) :
    encode.ker ≤ (evaluate (f (PresentedGroup.of false)) (f (PresentedGroup.of true))).ker := by
  intro p hp
  let t := f.comp (PresentedGroup.mk (rels b))
  have hr : t r = 1 := by
    change f (PresentedGroup.mk (rels b) r) = 1
    rw [PresentedGroup.one_of_mem (by simp [rels]), map_one]
  obtain ⟨k, hi, hj⟩ := (kernel p.toAdd.1 p.toAdd.2).mp hp
  have he : p = counts (r ^ k) := by
    rw [multiples]
    exact toAdd.injective (Prod.ext hi hj)
  change evaluate (t x) (t y) p = 1
  rw [he, ← MonoidHom.comp_apply, viaCounts, map_zpow, hr, one_zpow]

theorem universal (f : G b →* A) : ∃! k : Output →* A, k.comp (q b) = f := by
  let t := f.comp (PresentedGroup.mk (rels b))
  let L := evaluate (t x) (t y)
  let k := encode.liftOfSurjective onto ⟨L, respects b f⟩
  have hk : k.comp encode = L :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  have factor : k.comp (q b) = f := by
    apply MonoidHom.ext
    intro w
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ w
    change (k.comp encode) (counts w) = t w
    rw [hk]
    exact DFunLike.congr_fun (viaCounts t) w
  refine ⟨k, factor, fun k' hk' => ?_⟩
  apply MonoidHom.ext
  intro p
  obtain ⟨w, rfl⟩ := (coordinates b).1 p
  exact DFunLike.congr_fun (hk'.trans factor.symm) w

noncomputable def identify : Group.Abelianization (G b) ≃* Output := by
  let forward := Group.Abelianization.lift (q b)
  let back := (universal b Group.Abelianization.of).choose
  have agreement : back.comp (q b) = Group.Abelianization.of :=
    (universal b Group.Abelianization.of).choose_spec.1
  refine MonoidHom.toMulEquiv forward back ?_ ?_
  · apply Group.Abelianization.hom_ext
    exact agreement
  · apply MonoidHom.ext
    intro p
    obtain ⟨w, rfl⟩ := (coordinates b).1 p
    exact congrArg forward (DFunLike.congr_fun agreement w)

theorem compareQuotient (w : G b) :
    identify b (Group.Abelianization.of w) = q b w := rfl

theorem sameMatrix :
    matrix 0 0 = (counts r).toAdd.1 ∧ matrix 0 1 = (counts r).toAdd.2 ∧
    matrix 1 0 = (counts (extra b)).toAdd.1 ∧ matrix 1 1 = (counts (extra b)).toAdd.2 := by
  rw [(rows b).1, (rows b).2]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem answer :
    extra true ∈ Subgroup.normalClosure (rels true) ∧
    extra true ∉ Subgroup.normalClosure (rels false) ∧
    counts (extra true) = counts (extra false) ∧
    ∃ e : Group.Abelianization (G b) ≃* Output, ∀ w, e (Group.Abelianization.of w) = q b w :=
  ⟨different.1, different.2, (rows true).2.trans (rows false).2.symm,
   identify b, compareQuotient b⟩

abbrev Dial := Multiplicative (ZMod 6)
def setting (n : ZMod 6) : F →* Dial :=
  FreeGroup.lift (fun t => ofAdd (if t then n else 1))

theorem clockTest (n : ZMod 6) :
    (∃! g : G b →* Dial, g.comp (PresentedGroup.mk (rels b)) = setting n) ↔
      (1+n)+(1+n) = 0 := by
  rw [allowed, pow_two]
  have hx : setting n x = ofAdd 1 := by simp [setting, x]
  have hy : setting n y = ofAdd n := by simp [setting, y]
  rw [hx, hy]
  rfl

def message : F := x ^ (-1 : ℤ) * y ^ (3 : ℤ)

theorem clock :
    (∃! g : G b →* Dial, g.comp (PresentedGroup.mk (rels b)) = setting 2) ∧
    (¬ ∃ g : G b →* Dial, g.comp (PresentedGroup.mk (rels b)) = setting 3) ∧
    (1+2 : ZMod 6) ≠ 0 ∧ (1+3)+(1+3 : ZMod 6) = 2 ∧
    q b (PresentedGroup.mk (rels b) message) = ofAdd (1,4) ∧
    setting 2 message = ofAdd 5 := by
  rw [clockTest, projection, message, realise]
  refine ⟨by decide, ?_, by decide, by decide, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hu : ∃! g : G b →* Dial, g.comp (PresentedGroup.mk (rels b)) = setting 3 := by
      refine ⟨g, hg, ?_⟩
      intro g' hg'
      apply MonoidHom.ext
      intro w
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ w
      exact DFunLike.congr_fun (hg'.trans hg.symm) w
    have h := (clockTest b 3).mp hu
    exact (by decide : (1+3)+(1+3 : ZMod 6) ≠ 0) h
  · change (((-1 : ℤ) : ZMod 2), (3:ℤ) - (-1)) = ((1,4) : ZMod 2 × ℤ)
    decide
  · rw [map_mul, map_zpow, map_zpow]
    simp only [x, y, setting, FreeGroup.lift_apply_of]
    decide

/- Public endpoints combining the steps that belong to one claim in the reading. -/

theorem descent (f : F →* H) :
    (f r = 1 ∧ f (extra b) = 1 ↔ Subgroup.normalClosure (rels b) ≤ f.ker) ∧
    ((f r = 1 ∧ f (extra b) = 1) ↔
      ∃! g : G b →* H, g.comp (PresentedGroup.mk (rels b)) = f) :=
  ⟨normal b f, descend b f⟩

theorem additiveTest (f : F →* A) :
    f c = 1 ∧
    ((∃! g : G b →* A, g.comp (PresentedGroup.mk (rels b)) = f) ↔
      (f x * f y) ^ 2 = 1) :=
  ⟨invisible f, allowed b f⟩

theorem lostOrder :
    counts (extra true) = counts (extra false) ∧
    extra true ∈ Subgroup.normalClosure (rels true) ∧
    extra true ∉ Subgroup.normalClosure (rels false) :=
  ⟨(rows true).2.trans (rows false).2.symm, different⟩

theorem counter :
    Function.Surjective (q b) ∧
    q b (PresentedGroup.of false) = ofAdd (1, -1) ∧
    q b (PresentedGroup.of true) = ofAdd (0, 1) ∧
    ∀ w, q b (PresentedGroup.mk (rels b) w) = encode (counts w) :=
  ⟨(coordinates b).1, (coordinates b).2.1, (coordinates b).2.2, projection b⟩

theorem quotient :
    ∃ e : Group.Abelianization (G b) ≃* Output, ∀ w, e (Group.Abelianization.of w) = q b w :=
  ⟨identify b, compareQuotient b⟩

theorem half : (1+2)+(1+2 : ZMod 6) = 0 ∧ (1+2 : ZMod 6) ≠ 0 := by decide

theorem messages :
    counts c = counts 1 ∧ probe c 0 = 2 ∧ probe 1 0 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hr, _, hq⟩ := swaps
  rw [(cancel probe hr).2.1] at hq
  rw [map_one, map_one]
  exact ⟨invisible counts, hq, rfl⟩

end Arche.WordCounts
