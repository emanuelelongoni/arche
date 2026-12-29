import Mathlib

/-!
# Witnesses of false claims about small groups (zoo cluster)

One theorem for each witness atom.
-/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L8.B5

open Equiv

/-! ## Odd order -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The maps `x ↦ a x + b` of `ZMod 7` with `a ^ 3 = 1`. -/
def G21 : Subgroup (Perm (ZMod 7)) where
  carrier := {f | ∃ a b : ZMod 7, a ^ 3 = 1 ∧ ∀ x, f x = a * x + b}
  one_mem' := ⟨1, 0, one_pow 3, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    refine ⟨a * c, a * d + b, by rw [mul_pow, ha, hc, one_mul], fun x => ?_⟩
    rw [Perm.mul_apply, hg, hf]; ring
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    refine ⟨a ^ 2, -(a ^ 2 * b), by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow], fun x => ?_⟩
    have h : f (a ^ 2 * x + -(a ^ 2 * b)) = x := by
      rw [hf]
      linear_combination (x - b) * ha
    calc f⁻¹ x = f⁻¹ (f (a ^ 2 * x + -(a ^ 2 * b))) := by rw [h]
      _ = _ := by simp

/-- `f a b : x ↦ a x + b`. -/
def aff (a b : ZMod 7) (ha : a ^ 3 = 1) : Perm (ZMod 7) where
  toFun x := a * x + b
  invFun y := a ^ 2 * (y - b)
  left_inv x := by linear_combination x * ha
  right_inv y := by linear_combination (y - b) * ha

lemma aff_mem (a b : ZMod 7) (ha : a ^ 3 = 1) : aff a b ha ∈ G21 := ⟨a, b, ha, fun _ => rfl⟩

lemma card_G21 : Nat.card G21 = 21 := by
  let F : {a : ZMod 7 // a ^ 3 = 1} × ZMod 7 → G21 :=
    fun p => ⟨aff p.1.1 p.2 p.1.2, aff_mem _ _ _⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨c, hc⟩, d⟩ h
      have h' : ∀ x, a * x + b = c * x + d := fun x =>
        congrArg (fun f : G21 => (f : Perm (ZMod 7)) x) h
      have hbd : b = d := by simpa using h' 0
      have hac : a = c := by
        have := h' 1
        rw [hbd] at this
        simpa using this
      subst hbd hac; rfl
    · rintro ⟨f, a, b, ha, hf⟩
      refine ⟨(⟨a, ha⟩, b), Subtype.ext (Equiv.ext fun x => ?_)⟩
      exact (hf x).symm
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card]
  have : Fintype.card {a : ZMod 7 // a ^ 3 = 1} = 3 := by decide
  rw [this]

lemma solvable_G21 : Group.IsSolvable G21 := by
  have key : ∀ f g : G21, ∀ x : ZMod 7, ∀ a b : ZMod 7, (∀ y, f.1 y = a * y + b) →
      ∀ c d : ZMod 7, (∀ y, g.1 y = c * y + d) → (f * g).1 x = a * c * x + (a * d + b) := by
    intro f g x a b hf c d hg
    change f.1 (g.1 x) = _
    rw [hg, hf]; ring
  have slope : ∀ f : G21, ∃ a : ZMod 7, a = f.1 1 - f.1 0 ∧ a ^ 3 = 1 ∧
      ∀ x, f.1 x = a * x + f.1 0 := by
    rintro ⟨f, a, b, ha, hf⟩
    refine ⟨a, ?_, ha, fun x => ?_⟩
    · change a = f 1 - f 0
      rw [hf, hf]; ring
    · change f x = a * x + f 0
      rw [hf x, hf 0]; ring
  have ne0 : ∀ a : ZMod 7, a ^ 3 = 1 → a ≠ 0 := by
    intro a ha h; rw [h] at ha; exact absurd ha (by decide)
  have sl_ne : ∀ f : G21, f.1 1 - f.1 0 ≠ 0 := by
    intro f
    obtain ⟨a, h1, h2, _⟩ := slope f
    rw [← h1]; exact ne0 a h2
  let φ : G21 →* (ZMod 7)ˣ :=
    MonoidHom.mk' (fun f => Units.mk0 _ (sl_ne f)) (by
      intro f g
      apply Units.ext
      obtain ⟨a, h1, _, hf⟩ := slope f
      obtain ⟨c, h3, _, hg⟩ := slope g
      simp only [Units.val_mul, Units.val_mk0]
      rw [key f g 1 a _ hf c _ hg, key f g 0 a _ hf c _ hg, ← h1, ← h3]; ring)
  let T : Multiplicative (ZMod 7) →* G21 :=
    MonoidHom.mk' (fun b => ⟨aff 1 b.toAdd (one_pow 3), aff_mem _ _ _⟩) (by
      intro b c
      refine Subtype.ext (Equiv.ext fun x => ?_)
      change 1 * x + (b.toAdd + c.toAdd) = 1 * (1 * x + c.toAdd) + b.toAdd
      ring)
  refine Group.isSolvable_of_ker_le_range T φ ?_
  intro f hf
  have h1 : f.1 1 - f.1 0 = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.mp hf)
    simpa [φ] using this
  obtain ⟨a, h2, _, h3⟩ := slope f
  refine ⟨Multiplicative.ofAdd (f.1 0), Subtype.ext (Equiv.ext fun x => ?_)⟩
  change 1 * x + f.1 0 = f.1 x
  rw [h3 x, h2, h1]

/-- The group of affine maps is a non-trivial semidirect product `C₇ ⋊ C₃`. -/
lemma semidirect_G21 : ∃ φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)),
    φ ≠ 1 ∧ Nonempty (SemidirectProduct (Multiplicative (ZMod 7)) (Multiplicative (ZMod 3)) φ
      ≃* G21) := by
  have two4 : ∀ x : ZMod 7, 4 * (2 * x) = x := by decide
  have four2 : ∀ x : ZMod 7, 2 * (4 * x) = x := by decide
  let σ : MulAut (Multiplicative (ZMod 7)) :=
    { toFun := fun x => Multiplicative.ofAdd (2 * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (4 * x.toAdd)
      left_inv := fun x => congrArg Multiplicative.ofAdd (two4 x.toAdd)
      right_inv := fun x => congrArg Multiplicative.ofAdd (four2 x.toAdd)
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (mul_add 2 x.toAdd y.toAdd) }
  have σpow : ∀ (j : ℕ) (x : Multiplicative (ZMod 7)),
      (σ ^ j) x = Multiplicative.ofAdd (2 ^ j * x.toAdd) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      exact congrArg Multiplicative.ofAdd (by
        change 2 * (2 ^ j * x.toAdd) = 2 ^ (j + 1) * x.toAdd
        ring)
  have σ3 : σ ^ 3 = 1 := by
    refine MulEquiv.ext fun x => ?_
    rw [σpow]
    have h8 : ∀ y : ZMod 7, 2 ^ 3 * y = y := by decide
    exact congrArg Multiplicative.ofAdd (h8 x.toAdd)
  let φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) :=
    MonoidHom.mk' (fun k => σ ^ k.toAdd.val) (by
      intro a b
      change σ ^ (a.toAdd + b.toAdd).val = σ ^ a.toAdd.val * σ ^ b.toAdd.val
      rw [← pow_add, ZMod.val_add]
      exact (pow_eq_pow_mod _ σ3).symm)
  have p3 : ∀ a : ZMod 3, ((2 : ZMod 7) ^ a.val) ^ 3 = 1 := by decide
  have padd : ∀ a b : ZMod 3, (2 : ZMod 7) ^ (a + b).val = 2 ^ a.val * 2 ^ b.val := by decide
  let T : Multiplicative (ZMod 7) →* G21 :=
    MonoidHom.mk' (fun b => ⟨aff 1 b.toAdd (one_pow 3), aff_mem _ _ _⟩) (by
      intro b c
      refine Subtype.ext (Equiv.ext fun x => ?_)
      change 1 * x + (b.toAdd + c.toAdd) = 1 * (1 * x + c.toAdd) + b.toAdd
      ring)
  let U : Multiplicative (ZMod 3) →* G21 :=
    MonoidHom.mk' (fun k => ⟨aff (2 ^ k.toAdd.val) 0 (p3 _), aff_mem _ _ _⟩) (by
      intro a b
      refine Subtype.ext (Equiv.ext fun x => ?_)
      change 2 ^ (a.toAdd + b.toAdd).val * x + 0 =
        2 ^ a.toAdd.val * (2 ^ b.toAdd.val * x + 0) + 0
      rw [padd]; ring)
  have compat : ∀ k, T.comp (φ k).toMonoidHom = (MulAut.conj (U k)).toMonoidHom.comp T := by
    intro k
    refine MonoidHom.ext fun n => ?_
    change T ((σ ^ k.toAdd.val) n) = U k * T n * (U k)⁻¹
    rw [eq_mul_inv_iff_mul_eq, σpow]
    refine Subtype.ext (Equiv.ext fun x => ?_)
    change 1 * (2 ^ k.toAdd.val * x + 0) + 2 ^ k.toAdd.val * n.toAdd =
      2 ^ k.toAdd.val * (1 * x + n.toAdd) + 0
    ring
  let F := SemidirectProduct.lift (φ := φ) T U compat
  have surj : Function.Surjective F := by
    rintro ⟨f, a, b, ha, hf⟩
    have ex : ∀ a : ZMod 7, a ^ 3 = 1 → ∃ k : ZMod 3, 2 ^ k.val = a := by decide
    obtain ⟨k, hk⟩ := ex a ha
    refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd b) *
      SemidirectProduct.inr (Multiplicative.ofAdd k), ?_⟩
    rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    refine Subtype.ext (Equiv.ext fun x => ?_)
    change 1 * (2 ^ k.val * x + 0) + b = f x
    rw [hf, hk]; ring
  have : Finite (SemidirectProduct (Multiplicative (ZMod 7)) (Multiplicative (ZMod 3)) φ) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have bij : Function.Bijective F := by
    rw [Nat.bijective_iff_surjective_and_card]
    refine ⟨surj, ?_⟩
    rw [SemidirectProduct.card, card_G21, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rfl
  refine ⟨φ, fun h => ?_, ⟨MulEquiv.ofBijective F bij⟩⟩
  have := DFunLike.congr_fun (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3)))
    (Multiplicative.ofAdd (1 : ZMod 7))
  change (σ ^ 1) (Multiplicative.ofAdd (1 : ZMod 7)) = Multiplicative.ofAdd 1 at this
  rw [σpow] at this
  exact absurd (congrArg Multiplicative.toAdd this) (show ¬ (2 ^ 1 * 1 : ZMod 7) = 1 by decide)

/-- `grp.zoo.false-odd-order-groups-are-abelian.witness` -/
theorem oddOrderWitness :
    (Nat.card G21 = 21 ∧ Odd (Nat.card G21) ∧
      (∃ f g : G21, (∀ x, f.1 x = x + 1) ∧ (∀ x, g.1 x = 2 * x) ∧
        (∀ x, (f * g).1 x = 2 * x + 1) ∧ (∀ x, (g * f).1 x = 2 * x + 2) ∧ f * g ≠ g * f) ∧
      Group.IsSolvable G21) ∧
    (∃ φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)), φ ≠ 1 ∧
      Nonempty (SemidirectProduct (Multiplicative (ZMod 7)) (Multiplicative (ZMod 3)) φ ≃* G21)) ∧
    (Nat.card (MulAut (Multiplicative (ZMod 7))) = 6 ∧
      Nonempty (MulAut (Multiplicative (ZMod 7)) ≃* (ZMod 7)ˣ) ∧
      ∃ σ : MulAut (Multiplicative (ZMod 7)),
        (∀ x : ZMod 7, σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (2 * x)) ∧
        orderOf σ = 3) ∧
    (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N), φ ≠ 1 →
      ∃ x y : SemidirectProduct N H φ, x * y ≠ y * x) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → ∀ a b : G, a * b = b * a) := by
  have h2 : (2 : ZMod 7) ^ 3 = 1 := by decide
  let f : G21 := ⟨aff 1 1 (one_pow 3), aff_mem _ _ _⟩
  let g : G21 := ⟨aff 2 0 h2, aff_mem _ _ _⟩
  have hf : ∀ x, f.1 x = x + 1 := fun x => by change 1 * x + 1 = x + 1; ring
  have hg : ∀ x, g.1 x = 2 * x := fun x => by change 2 * x + 0 = 2 * x; ring
  have hfg : ∀ x, (f * g).1 x = 2 * x + 1 := fun x => by
    change f.1 (g.1 x) = _; rw [hg, hf]
  have hgf : ∀ x, (g * f).1 x = 2 * x + 2 := fun x => by
    change g.1 (f.1 x) = _; rw [hf, hg]; ring
  have hne : f * g ≠ g * f := by
    intro h
    have := congrArg (fun k : G21 => k.1 0) h
    simp only [hfg, hgf] at this
    exact absurd this (by decide)
  have hodd : Odd (Nat.card G21) := by rw [card_G21]; decide
  have e : MulAut (Multiplicative (ZMod 7)) ≃* (ZMod 7)ˣ := by
    have h := IsCyclic.mulAutMulEquiv (Multiplicative (ZMod 7))
    have hc : Nat.card (Multiplicative (ZMod 7)) = 7 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [hc] at h
    exact h
  refine ⟨⟨card_G21, hodd, ⟨f, g, hf, hg, hfg, hgf, hne⟩, solvable_G21⟩, semidirect_G21, ⟨?_, ⟨e⟩, ?_⟩, ?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]
  · have two4 : ∀ x : ZMod 7, 4 * (2 * x) = x := by decide
    have four2 : ∀ x : ZMod 7, 2 * (4 * x) = x := by decide
    let σ : MulAut (Multiplicative (ZMod 7)) :=
      { toFun := fun x => Multiplicative.ofAdd (2 * x.toAdd)
        invFun := fun x => Multiplicative.ofAdd (4 * x.toAdd)
        left_inv := fun x => congrArg Multiplicative.ofAdd (two4 x.toAdd)
        right_inv := fun x => congrArg Multiplicative.ofAdd (four2 x.toAdd)
        map_mul' := fun x y => congrArg Multiplicative.ofAdd (mul_add 2 x.toAdd y.toAdd) }
    refine ⟨σ, fun x => rfl, ?_⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · refine MulEquiv.ext fun x => ?_
      have h8 : ∀ y : ZMod 7, 2 * (2 * (2 * y)) = y := by decide
      exact congrArg Multiplicative.ofAdd (h8 x.toAdd)
    · intro h
      have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 7))
      exact absurd (congrArg Multiplicative.toAdd this) (show ¬ (2 * 1 : ZMod 7) = 1 by decide)
  · intro N H _ _ φ hφ
    obtain ⟨h, hh⟩ : ∃ h, φ h ≠ 1 := by
      by_contra hc
      push Not at hc
      exact hφ (MonoidHom.ext hc)
    obtain ⟨n, hn⟩ : ∃ n, φ h n ≠ n := by
      by_contra hc
      push Not at hc
      exact hh (MulEquiv.ext hc)
    refine ⟨SemidirectProduct.inr h, SemidirectProduct.inl n, fun hc => hn ?_⟩
    have := congrArg SemidirectProduct.left hc
    simpa using this
  · intro h
    exact hne (h G21 hodd f g)

/-! ## Subgroups of order three -/

lemma mem_zp3 {G : Type*} [Group G] {g : G} (hg : g ^ 3 = 1) (x : G) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 := by
  constructor
  · rintro ⟨n, rfl⟩
    have h3 : g ^ (3 : ℤ) = 1 := by exact_mod_cast hg
    have : g ^ n = g ^ (n % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 3]
      rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]
    change g ^ n = 1 ∨ g ^ n = g ∨ g ^ n = g ^ 2
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [‹g ^ n = g ^ (n % 3)›, h]
    · left; simp
    · right; left; simp
    · right; right; exact zpow_natCast g 2
  · rintro (rfl | rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
    · exact pow_mem (Subgroup.mem_zpowers _) 2

/-- The four subgroups of order three, from a list of generators checked by computation. -/
lemma four_subgroups {G : Type*} [Group G] [Finite G] (x : Fin 4 → G)
    (h3 : ∀ i, x i ^ 3 = 1) (h1 : ∀ i, x i ≠ 1)
    (hd : ∀ i j, (x j = x i ∨ x j = x i ^ 2) → i = j)
    (hall : ∀ g : G, g ^ 3 = 1 → g ≠ 1 → ∃ i, g = x i ∨ g = x i ^ 2) :
    (∀ H : Subgroup G, Nat.card H = 3 ↔ ∃ i, H = Subgroup.zpowers (x i)) ∧
      Function.Injective (fun i => Subgroup.zpowers (x i)) ∧
      Nat.card {H : Subgroup G // Nat.card H = 3} = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : ∀ i, Nat.card (Subgroup.zpowers (x i)) = 3 := fun i => by
    rw [Nat.card_zpowers, orderOf_eq_prime (h3 i) (h1 i)]
  have hH : ∀ H : Subgroup G, Nat.card H = 3 ↔ ∃ i, H = Subgroup.zpowers (x i) := by
    intro H
    constructor
    · intro h
      obtain ⟨⟨g, hg⟩, hg1⟩ := H.ne_bot_iff_exists_ne_one.mp (by
        rintro rfl
        simp at h)
      replace hg1 : g ≠ 1 := fun e => hg1 (Subtype.ext e)
      have hg3 : g ^ 3 = 1 := by
        have := pow_card_eq_one' (G := H) (x := ⟨g, hg⟩)
        rw [h] at this
        exact congrArg Subtype.val this
      obtain ⟨i, hi⟩ := hall g hg3 hg1
      refine ⟨i, (Subgroup.eq_of_le_of_card_ge ?_ (by rw [h, hc])).symm⟩
      rw [Subgroup.zpowers_le]
      rcases hi with rfl | rfl
      · exact hg
      · have : (x i ^ 2) ^ 2 = x i := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, h3, one_mul, pow_one]
        rw [← this]; exact pow_mem hg 2
    · rintro ⟨i, rfl⟩; exact hc i
  have hinj : Function.Injective (fun i => Subgroup.zpowers (x i)) := by
    intro i j h
    have : x j ∈ Subgroup.zpowers (x i) := by
      rw [show Subgroup.zpowers (x i) = Subgroup.zpowers (x j) from h]
      exact Subgroup.mem_zpowers _
    rcases (mem_zp3 (h3 i) _).mp this with h' | h'
    · exact absurd h' (h1 j)
    · exact hd i j h'
  refine ⟨hH, hinj, ?_⟩
  have : Nat.card (Fin 4) = Nat.card {H : Subgroup G // Nat.card H = 3} :=
    Nat.card_eq_of_bijective (fun i => ⟨Subgroup.zpowers (x i), hc i⟩)
      ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨H, h⟩ => by
        obtain ⟨i, hi⟩ := (hH H).mp h
        exact ⟨i, Subtype.ext hi.symm⟩⟩
  rw [← this, Nat.card_eq_fintype_card, Fintype.card_fin]

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def u : SL := ⟨!![1, 1; 0, 1], by decide⟩

def gen : Fin 4 → SL :=
  ![u, ⟨!![1, 0; -1, 1], by decide⟩, ⟨!![0, 1; -1, -1], by decide⟩, ⟨!![-1, 1; -1, 0], by decide⟩]

noncomputable instance : Fintype (Sylow 3 SL) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Sylow 3 SL) := Classical.decEq _

def c3 : Fin 4 → Perm (Fin 4) :=
  ![swap 1 2 * swap 2 3, swap 0 2 * swap 2 3, swap 0 1 * swap 1 3, swap 0 1 * swap 1 2]

lemma SL_card : Fintype.card SL = 24 := by decide +kernel
lemma SL_h3 : ∀ i, gen i ^ 3 = 1 := by decide +kernel
lemma SL_h1 : ∀ i, gen i ≠ 1 := by decide +kernel
lemma SL_hd : ∀ i j, (gen j = gen i ∨ gen j = gen i ^ 2) → i = j := by decide +kernel
lemma SL_hall : ∀ g : SL, g ^ 3 = 1 → g ≠ 1 → ∃ i, g = gen i ∨ g = gen i ^ 2 := by decide +kernel
lemma SL_inv2 : Fintype.card {g : SL // g ^ 2 = 1 ∧ g ≠ 1} = 1 := by decide +kernel
lemma S4_inv2 : Fintype.card {g : Perm (Fin 4) // g ^ 2 = 1 ∧ g ≠ 1} = 9 := by decide +kernel
lemma S4_h3 : ∀ i, c3 i ^ 3 = 1 := by decide +kernel
lemma S4_h1 : ∀ i, c3 i ≠ 1 := by decide +kernel
lemma S4_hd : ∀ i j, (c3 j = c3 i ∨ c3 j = c3 i ^ 2) → i = j := by decide +kernel
lemma S4_hall : ∀ g : Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 → ∃ i, g = c3 i ∨ g = c3 i ^ 2 := by
  decide +kernel

lemma SL_norm : ∀ i, ∀ g : SL,
    (∀ h : SL, (h = 1 ∨ h = gen i ∨ h = gen i ^ 2) ↔
      (g * h * g⁻¹ = 1 ∨ g * h * g⁻¹ = gen i ∨ g * h * g⁻¹ = gen i ^ 2)) ↔
    (g * gen i * g⁻¹ = gen i ∨ g * gen i * g⁻¹ = gen i ^ 2) := by decide +kernel

lemma SL_normu : ∀ g : SL, (g * u * g⁻¹ = u ∨ g * u * g⁻¹ = u ^ 2) ↔
    (g = 1 ∨ g = -1 ∨ g = u ∨ g = -u ∨ g = u⁻¹ ∨ g = -u⁻¹) := by decide +kernel

lemma SL_inter : ∀ g : SL, (∀ i, g * gen i * g⁻¹ = gen i ∨ g * gen i * g⁻¹ = gen i ^ 2) ↔
    (g = 1 ∨ g = -1) := by decide +kernel

lemma S4_norm : ∀ i, ∀ g : Perm (Fin 4),
    (∀ h : Perm (Fin 4), (h = 1 ∨ h = c3 i ∨ h = c3 i ^ 2) ↔
      (g * h * g⁻¹ = 1 ∨ g * h * g⁻¹ = c3 i ∨ g * h * g⁻¹ = c3 i ^ 2)) ↔ g i = i := by
  decide +kernel

lemma mem_norm3 {G : Type*} [Group G] {x : G} (h3 : x ^ 3 = 1) (g : G) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers x : Set G) ↔
      ∀ h : G, (h = 1 ∨ h = x ∨ h = x ^ 2) ↔
        (g * h * g⁻¹ = 1 ∨ g * h * g⁻¹ = x ∨ g * h * g⁻¹ = x ^ 2) := by
  rw [Subgroup.mem_normalizer_iff]
  exact forall_congr' fun h => iff_congr (mem_zp3 h3 h) (mem_zp3 h3 _)

/-- `grp.zoo.false-order-24-with-four-subgroups-of-order-three-is-s4.witness` -/
theorem fourSylowWitness :
    (Nat.card SL = 24 ∧ Nat.card {H : Subgroup SL // Nat.card H = 3} = 4 ∧
      IsEmpty (SL ≃* Perm (Fin 4))) ∧
    (∀ g : SL, g ∈ Subgroup.normalizer (Subgroup.zpowers u : Set SL) ↔
      (g = 1 ∨ g = -1 ∨ g = u ∨ g = -u ∨ g = u⁻¹ ∨ g = -u⁻¹)) ∧
    (Nat.card (Subgroup.normalizer (Subgroup.zpowers u : Set SL)) = 6 ∧
      (Subgroup.normalizer (Subgroup.zpowers u : Set SL)).index = 4) ∧
    (∃ φ : SL →* Perm (Sylow 3 SL),
      (∀ (g : SL) (P : Sylow 3 SL), φ g P = g • P) ∧
      (∀ H : Subgroup SL, Nat.card H = 3 ↔ ∃ P : Sylow 3 SL, P.toSubgroup = H) ∧
      Nat.card (Sylow 3 SL) = 4 ∧
      φ.ker = ⨅ P : Sylow 3 SL, Subgroup.normalizer (P.toSubgroup : Set SL) ∧
      (∀ g : SL, g ∈ φ.ker ↔ (g = 1 ∨ g = -1)) ∧
      Nat.card φ.ker = 2 ∧
      φ.range = alternatingGroup (Sylow 3 SL) ∧
      Nonempty (φ.range ≃* alternatingGroup (Fin 4))) ∧
    (∃ P : Fin 4 → Subgroup (Perm (Fin 4)),
      (∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 3 ↔ ∃ i, H = P i) ∧
      Function.Injective P ∧
      (∀ i g, g ∈ Subgroup.normalizer (P i : Set (Perm (Fin 4))) ↔ g i = i) ∧
      (∀ i, Nonempty (Subgroup.normalizer (P i : Set (Perm (Fin 4))) ≃* Perm (Fin 3))) ∧
      (⨅ i, Subgroup.normalizer (P i : Set (Perm (Fin 4)))) = ⊥) ∧
    ¬ (∀ (G : Type) [Group G], Nat.card G = 24 →
        Nat.card {H : Subgroup G // Nat.card H = 3} = 4 → Nonempty (G ≃* Perm (Fin 4))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hH, hinj, hcard⟩ := four_subgroups gen SL_h3 SL_h1 SL_hd SL_hall
  obtain ⟨hH4, hinj4, _⟩ := four_subgroups c3 S4_h3 S4_h1 S4_hd S4_hall
  have c24 : Nat.card SL = 24 := by rw [Nat.card_eq_fintype_card, SL_card]
  have niso : IsEmpty (SL ≃* Perm (Fin 4)) := by
    refine ⟨fun e => ?_⟩
    have E : {g : SL // g ^ 2 = 1 ∧ g ≠ 1} ≃ {g : Perm (Fin 4) // g ^ 2 = 1 ∧ g ≠ 1} :=
      e.toEquiv.subtypeEquiv fun g => by
        change _ ↔ e g ^ 2 = 1 ∧ e g ≠ 1
        rw [← map_pow, MulEquiv.map_eq_one_iff, Ne, Ne, MulEquiv.map_eq_one_iff]
    have := Fintype.card_congr E
    rw [SL_inv2, S4_inv2] at this
    omega
  have nu : ∀ g : SL, g ∈ Subgroup.normalizer (Subgroup.zpowers u : Set SL) ↔
      (g = 1 ∨ g = -1 ∨ g = u ∨ g = -u ∨ g = u⁻¹ ∨ g = -u⁻¹) := by
    intro g
    have h0 : gen 0 = u := rfl
    have h3 : u ^ 3 = 1 := h0 ▸ SL_h3 0
    rw [mem_norm3 h3, ← h0, SL_norm 0 g, h0]
    exact SL_normu g
  have nucard : Nat.card (Subgroup.normalizer (Subgroup.zpowers u : Set SL)) = 6 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight nu), Nat.card_eq_fintype_card]
    decide +kernel
  have nuindex : (Subgroup.normalizer (Subgroup.zpowers u : Set SL)).index = 4 := by
    have := Subgroup.card_mul_index (Subgroup.normalizer (Subgroup.zpowers u : Set SL))
    rw [nucard, c24] at this
    omega
  have fac : (Nat.card SL).factorization 3 = 1 := by
    rw [c24, show 24 = 3 * 8 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have syl : ∀ H : Subgroup SL, Nat.card H = 3 ↔ ∃ P : Sylow 3 SL, P.toSubgroup = H := by
    intro H
    constructor
    · intro h
      refine ⟨Sylow.ofCard H (by rw [h, fac, pow_one]), rfl⟩
    · rintro ⟨P, rfl⟩
      rw [P.card_eq_multiplicity, fac, pow_one]
  have sylcard : Nat.card (Sylow 3 SL) = 4 := by
    rw [← hcard]
    refine Nat.card_eq_of_bijective (fun P => ⟨P.toSubgroup, (syl _).mpr ⟨P, rfl⟩⟩) ⟨?_, ?_⟩
    · intro P Q h
      exact Sylow.ext (congrArg Subtype.val h)
    · rintro ⟨H, h⟩
      obtain ⟨P, hP⟩ := (syl H).mp h
      exact ⟨P, Subtype.ext hP⟩
  let φ : SL →* Perm (Sylow 3 SL) := MulAction.toPermHom SL (Sylow 3 SL)
  have kerinf : φ.ker = ⨅ P : Sylow 3 SL, Subgroup.normalizer (P.toSubgroup : Set SL) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
    constructor
    · intro h P
      exact Sylow.smul_eq_iff_mem_normalizer.mp (DFunLike.congr_fun h P)
    · intro h
      exact Equiv.ext fun P => Sylow.smul_eq_iff_mem_normalizer.mpr (h P)
  have kermem : ∀ g : SL, g ∈ φ.ker ↔ (g = 1 ∨ g = -1) := by
    intro g
    rw [kerinf, Subgroup.mem_iInf, ← SL_inter g]
    constructor
    · intro h i
      obtain ⟨P, hP⟩ := (syl _).mp ((hH _).mpr ⟨i, rfl⟩)
      have := h P
      rw [hP, mem_norm3 (SL_h3 i), SL_norm i g] at this
      exact this
    · intro h P
      obtain ⟨i, hi⟩ := (hH P.toSubgroup).mp ((syl _).mpr ⟨P, rfl⟩)
      rw [hi, mem_norm3 (SL_h3 i), SL_norm i g]
      exact h i
  have kercard : Nat.card φ.ker = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight kermem), Nat.card_eq_fintype_card]
    decide +kernel
  have e4 : Sylow 3 SL ≃ Fin 4 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, sylcard])
  have rangecard : Nat.card φ.range = 12 := by
    have h1 := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_ker, kercard, c24] at h1
    omega
  have rangeA : φ.range = alternatingGroup (Sylow 3 SL) := by
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have h1 := Subgroup.card_mul_index φ.range
    rw [rangecard, Nat.card_perm, sylcard] at h1
    have : Nat.factorial 4 = 24 := rfl
    omega
  have eA : φ.range ≃* alternatingGroup (Fin 4) :=
    (MulEquiv.subgroupCongr rangeA).trans (Equiv.altCongrHom e4)
  have nfix : ∀ i g, g ∈ Subgroup.normalizer (Subgroup.zpowers (c3 i) : Set (Perm (Fin 4))) ↔
      g i = i := by
    intro i g
    rw [mem_norm3 (S4_h3 i)]
    exact S4_norm i g
  have S3 : ∀ i, Nonempty (Subgroup.normalizer (Subgroup.zpowers (c3 i) : Set (Perm (Fin 4)))
      ≃* Perm (Fin 3)) := by
    intro i
    let ψ : Perm {x : Fin 4 // x ≠ i} →* Perm (Fin 4) := Perm.ofSubtype
    have hr : ψ.range = Subgroup.normalizer (Subgroup.zpowers (c3 i) : Set (Perm (Fin 4))) := by
      ext g
      rw [nfix]
      constructor
      · rintro ⟨f, rfl⟩
        exact Perm.ofSubtype_apply_of_not_mem f (by simp)
      · intro h
        have hp : ∀ x, g x ≠ i ↔ x ≠ i := fun x => by
          constructor
          · rintro hx rfl; exact hx h
          · intro hx _hc
            exact hx (g.injective (_hc.trans h.symm))
        refine ⟨g.subtypePerm hp, ?_⟩
        refine Perm.ofSubtype_subtypePerm hp (fun x hx => ?_)
        rintro rfl; exact hx h
    have e3 : {x : Fin 4 // x ≠ i} ≃ Fin 3 := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin])
    exact ⟨((MonoidHom.ofInjective (f := ψ) Perm.ofSubtype_injective).trans
      (MulEquiv.subgroupCongr hr)).symm.trans e3.permCongrHom⟩
  refine ⟨⟨c24, hcard, niso⟩, nu, ⟨nucard, nuindex⟩,
    ⟨φ, fun _ _ => rfl, syl, sylcard, kerinf, kermem, kercard, rangeA, ⟨eA⟩⟩,
    ⟨fun i => Subgroup.zpowers (c3 i), hH4, hinj4, nfix, S3, ?_⟩,
    fun h => ?_⟩
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_iInf] at hg
    exact Subgroup.mem_bot.mpr (Equiv.ext fun i => (nfix i g).mp (hg i))
  · obtain ⟨e⟩ := h SL c24 hcard
    exact niso.false e

/-! ## A relation dropped -/

/-- `grp.zoo.false-order-and-two-orders-give-dihedral.witness` -/
theorem droppedRelationWitness :
    (∃ r s : Multiplicative (ZMod 6), orderOf r = 3 ∧ orderOf s = 2 ∧
      Subgroup.closure {r, s} = ⊤ ∧ Nat.card (Multiplicative (ZMod 6)) = 2 * 3 ∧
      (∀ a b : Multiplicative (ZMod 6), a * b = b * a) ∧ s * r * s⁻¹ ≠ r⁻¹ ∧
      IsEmpty (Multiplicative (ZMod 6) ≃* DihedralGroup 3) ∧
      ∃ a b : DihedralGroup 3, a * b ≠ b * a) ∧
    (∃ i j : QuaternionGroup 2, Nat.card (QuaternionGroup 2) = 2 * 4 ∧ orderOf i = 4 ∧
      Subgroup.closure {i, j} = ⊤ ∧ j * i * j⁻¹ = i⁻¹ ∧ j ^ 2 ≠ 1 ∧ j ^ 2 = i ^ 2 ∧
      j ^ 2 ∈ Subgroup.zpowers i ∧
      Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 ∧
      (∀ g : DihedralGroup 4, orderOf g = 2 ↔
        (∃ k, g = DihedralGroup.sr k) ∨ g = DihedralGroup.r 2) ∧
      Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 ∧
      IsEmpty (QuaternionGroup 2 ≃* DihedralGroup 4)) ∧
    ¬ (∀ (n : ℕ) (G : Type) [Group G], Nat.card G = 2 * n → ∀ r s : G, orderOf r = n →
        Subgroup.closure {r, s} = ⊤ → Nonempty (G ≃* DihedralGroup n)) := by
  have D3 : (DihedralGroup.r 1 * DihedralGroup.sr 0 : DihedralGroup 3) ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let r : Multiplicative (ZMod 6) := Multiplicative.ofAdd 2
  let s : Multiplicative (ZMod 6) := Multiplicative.ofAdd 3
  have hr : orderOf r = 3 := orderOf_eq_prime (by decide) (by decide)
  have hs : orderOf s = 2 := orderOf_eq_prime (by decide) (by decide)
  have hgen : Subgroup.closure {r, s} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : Multiplicative (ZMod 6), ∃ a b : Fin 6, x = r ^ (a : ℕ) * s ^ (b : ℕ) := by
      decide
    obtain ⟨a, b, rfl⟩ := key x
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  have h6 : Nat.card (Multiplicative (ZMod 6)) = 2 * 3 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have niso6 : IsEmpty (Multiplicative (ZMod 6) ≃* DihedralGroup 3) := by
    refine ⟨fun e => ?_⟩
    have : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 := by
      apply e.symm.injective
      rw [map_mul, map_mul, mul_comm]
    exact D3 this
  let i : QuaternionGroup 2 := QuaternionGroup.a 1
  let j : QuaternionGroup 2 := QuaternionGroup.xa 0
  have hi : orderOf i = 4 := QuaternionGroup.orderOf_a_one
  have Qgen : Subgroup.closure {i, j} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have key : ∀ x : QuaternionGroup 2, ∃ a b : Fin 4, x = i ^ (a : ℕ) * j ^ (b : ℕ) := by
      decide
    obtain ⟨a, b, rfl⟩ := key x
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  have ord2 : ∀ (G : Type) [Group G] (g : G), orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 :=
    fun G _ g => orderOf_eq_prime_iff
  have Q2 : Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (ord2 _)), Nat.card_eq_fintype_card]
    decide
  have D2 : Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (ord2 _)), Nat.card_eq_fintype_card]
    decide
  have Dchar : ∀ g : DihedralGroup 4, orderOf g = 2 ↔
      (∃ k, g = DihedralGroup.sr k) ∨ g = DihedralGroup.r 2 := by
    intro g
    rw [ord2]
    revert g
    decide
  have nisoQ : IsEmpty (QuaternionGroup 2 ≃* DihedralGroup 4) := by
    refine ⟨fun e => ?_⟩
    have := Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun g => orderOf g = 2)
      (q := fun g => orderOf g = 2) fun g => by
        change _ ↔ orderOf (e g) = 2
        rw [MulEquiv.orderOf_eq])
    rw [Q2, D2] at this
    omega
  refine ⟨⟨r, s, hr, hs, hgen, h6, mul_comm, by decide, niso6, _, _, D3⟩,
    ⟨i, j, ?_, hi, Qgen, by decide, by decide, by decide, ?_, Q2, Dchar, D2, nisoQ⟩, fun h => ?_⟩
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · rw [show j ^ 2 = i ^ 2 by decide]
    exact pow_mem (Subgroup.mem_zpowers _) 2
  · obtain ⟨e⟩ := h 3 _ h6 r s hr hgen
    exact niso6.false e

/-! ## Order of a product -/

/-- `grp.zoo.false-order-of-a-product-divides-lcm.witness` -/
theorem productOrderWitness :
    (∃ x y : Perm (Fin 3), x = swap 0 1 ∧ y = swap 0 2 ∧
      orderOf x = 2 ∧ orderOf y = 2 ∧ x * y = (finRotate 3)⁻¹ ∧ y * x = finRotate 3 ∧
      y * x ≠ x * y ∧ orderOf (x * y) = 3 ∧ ¬ orderOf (x * y) ∣ Nat.lcm (orderOf x) (orderOf y)) ∧
    (∀ n : ℕ, 0 < n → ∃ x y : DihedralGroup n, orderOf x = 2 ∧ orderOf y = 2 ∧
      Subgroup.closure {x, y} = ⊤ ∧ orderOf (x * y) = n) ∧
    ¬ (∀ (G : Type) [Group G] (x y : G), orderOf (x * y) ∣ Nat.lcm (orderOf x) (orderOf y)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : Perm (Fin 3) := swap 0 1
  let y : Perm (Fin 3) := swap 0 2
  have hx : orderOf x = 2 := orderOf_eq_prime (by decide) (by decide)
  have hy : orderOf y = 2 := orderOf_eq_prime (by decide) (by decide)
  have hxy : orderOf (x * y) = 3 := orderOf_eq_prime (by decide) (by decide)
  have nd : ¬ orderOf (x * y) ∣ Nat.lcm (orderOf x) (orderOf y) := by
    rw [hxy, hx, hy]; decide
  refine ⟨⟨x, y, rfl, rfl, hx, hy, by decide, by decide, by decide, hxy, nd⟩, ?_,
    fun h => nd (h _ x y)⟩
  intro n hn
  have : NeZero n := ⟨hn.ne'⟩
  have hsr : ∀ k : ZMod n, orderOf (DihedralGroup.sr k) = 2 := fun k =>
    DihedralGroup.orderOf_sr k
  have hprod : DihedralGroup.sr (0 : ZMod n) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by
    rw [DihedralGroup.sr_mul_sr, sub_zero]
  refine ⟨DihedralGroup.sr 0, DihedralGroup.sr 1, hsr 0, hsr 1, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    set C := Subgroup.closure {DihedralGroup.sr (0 : ZMod n), DihedralGroup.sr 1}
    have h0 : DihedralGroup.sr (0 : ZMod n) ∈ C := Subgroup.subset_closure (by simp)
    have h1 : DihedralGroup.r (1 : ZMod n) ∈ C := by
      rw [← hprod]
      exact mul_mem h0 (Subgroup.subset_closure (by simp))
    have hr : ∀ k : ZMod n, DihedralGroup.r k ∈ C := by
      intro k
      have := pow_mem h1 k.val
      rwa [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at this
    rcases g with k | k
    · exact hr k
    · have := mul_mem h0 (hr k)
      rwa [DihedralGroup.sr_mul_r, zero_add] at this
  · rw [hprod, DihedralGroup.orderOf_r_one]

/-! ## Order statistics -/

abbrev A := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)
abbrev B := Multiplicative (ZMod 2) × QuaternionGroup 2

lemma count_orders {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (h4 : ∀ g : G, g ^ 4 = 1) (hc : Fintype.card G = 16)
    (h2 : Fintype.card {g : G // g ^ 2 = 1} = 4)
    (h2' : Fintype.card {g : G // g ^ 2 = 1 ∧ g ≠ 1} = 3)
    (h4' : Fintype.card {g : G // ¬ g ^ 2 = 1} = 12) (n : ℕ) :
    Nat.card {g : G // orderOf g = n} =
      if n = 1 then 1 else if n = 2 then 3 else if n = 4 then 12 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o2 : ∀ g : G, orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := fun g => orderOf_eq_prime_iff
  have o4 : ∀ g : G, orderOf g = 4 ↔ ¬ g ^ 2 = 1 := by
    intro g
    constructor
    · intro h hg
      have := orderOf_dvd_of_pow_eq_one hg
      rw [h] at this
      exact absurd this (by decide)
    · intro h
      exact orderOf_eq_prime_pow (p := 2) (n := 1) h (h4 g)
  split_ifs with a b c
  · subst a
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : G => orderOf_eq_one_iff)]
    exact Nat.card_unique
  · subst b
    rw [Nat.card_congr (Equiv.subtypeEquivRight o2), Nat.card_eq_fintype_card, h2']
  · subst c
    rw [Nat.card_congr (Equiv.subtypeEquivRight o4), Nat.card_eq_fintype_card, h4']
  · have : IsEmpty {g : G // orderOf g = n} := by
      refine ⟨fun ⟨g, hg⟩ => ?_⟩
      have d := orderOf_dvd_of_pow_eq_one (h4 g)
      rw [hg] at d
      have le := Nat.le_of_dvd (by norm_num) d
      interval_cases n <;> omega
    exact Nat.card_of_isEmpty

lemma exp4 {G : Type} [Group G] (h4 : ∀ g : G, g ^ 4 = 1) (g : G) (hg : orderOf g = 4) :
    Monoid.exponent G = 4 := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one h4)
  rw [← hg]
  exact Monoid.order_dvd_exponent g

/-- `grp.zoo.false-order-statistics-determine-the-group.witness` -/
theorem orderStatisticsWitness :
    (∀ a b : A, a * b = b * a) ∧
    (∃ H : Subgroup B, Nonempty (H ≃* QuaternionGroup 2) ∧ ∃ a ∈ H, ∃ b ∈ H, a * b ≠ b * a) ∧
    (Nat.card A = 16 ∧ Nat.card B = 16 ∧ Monoid.exponent A = 4 ∧ Monoid.exponent B = 4) ∧
    (Nat.card {g : A // g ^ 2 = 1} = 4 ∧ Nat.card {g : B // g ^ 2 = 1} = 4) ∧
    (∀ q : QuaternionGroup 2, q ^ 2 = 1 ↔ q = 1 ∨ q = QuaternionGroup.a 2) ∧
    (∀ n, Nat.card {g : A // orderOf g = n} = Nat.card {g : B // orderOf g = n}) ∧
    (∀ n, Nat.card {g : A // orderOf g = n} =
      if n = 1 then 1 else if n = 2 then 3 else if n = 4 then 12 else 0) ∧
    IsEmpty (A ≃* B) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      (∀ n, Nat.card {g : G // orderOf g = n} = Nat.card {g : H // orderOf g = n}) →
      Nonempty (G ≃* H)) := by
  have a4 : ∀ g : A, g ^ 4 = 1 := by decide
  have b4 : ∀ g : B, g ^ 4 = 1 := by decide
  have ac : Fintype.card A = 16 := by decide
  have bc : Fintype.card B = 16 := by decide
  have a2 : Fintype.card {g : A // g ^ 2 = 1} = 4 := by decide
  have b2 : Fintype.card {g : B // g ^ 2 = 1} = 4 := by decide
  have cA := count_orders a4 ac a2 (by decide) (by decide)
  have cB := count_orders b4 bc b2 (by decide) (by decide)
  have same : ∀ n, Nat.card {g : A // orderOf g = n} = Nat.card {g : B // orderOf g = n} :=
    fun n => (cA n).trans (cB n).symm
  have niso : IsEmpty (A ≃* B) := by
    refine ⟨fun e => ?_⟩
    have : ((1, QuaternionGroup.a 1) : B) * (1, QuaternionGroup.xa 0) =
        (1, QuaternionGroup.xa 0) * (1, QuaternionGroup.a 1) := by
      apply e.symm.injective
      rw [map_mul, map_mul, mul_comm]
    exact absurd this (by decide)
  have ex : ∀ (G : Type) [Group G] (g : G), g ^ 4 = 1 → g ^ 2 ≠ 1 → orderOf g = 4 := by
    intro G _ g h h'
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) h' h
  refine ⟨mul_comm, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, by decide, same, cA, niso, fun h => ?_⟩
  · let f := MonoidHom.inr (Multiplicative (ZMod 2)) (QuaternionGroup 2)
    have hf : Function.Injective f := fun a b h => congrArg Prod.snd h
    refine ⟨f.range, ⟨(MonoidHom.ofInjective hf).symm⟩,
      f (QuaternionGroup.a 1), ⟨_, rfl⟩, f (QuaternionGroup.xa 0), ⟨_, rfl⟩, ?_⟩
    decide
  · rw [Nat.card_eq_fintype_card, ac]
  · rw [Nat.card_eq_fintype_card, bc]
  · exact exp4 a4 (Multiplicative.ofAdd 1, 1) (ex _ _ (a4 _) (by decide))
  · exact exp4 b4 (1, QuaternionGroup.a 1) (ex _ _ (b4 _) (by decide))
  · rw [Nat.card_eq_fintype_card, a2]
  · rw [Nat.card_eq_fintype_card, b2]
  · obtain ⟨e⟩ := h A B same
    exact niso.false e

/-! ## Equal order, not conjugate -/

/-- `grp.zoo.false-permutations-of-equal-order-are-conjugate.witness` -/
theorem equalOrderWitness :
    (∃ x y : Perm (Fin 4), x = swap 0 1 ∧ y = swap 0 1 * swap 2 3 ∧
      orderOf x = 2 ∧ orderOf y = 2 ∧ ¬ IsConj x y ∧
      x.cycleType = {2} ∧ y.cycleType = {2, 2} ∧
      Nat.card (Subgroup.centralizer ({x} : Set (Perm (Fin 4)))) = 4 ∧
      Nat.card (Subgroup.centralizer ({y} : Set (Perm (Fin 4)))) = 8) ∧
    (∀ (G : Type) [Group G] (a b : G), IsConj a b → ∃ c : G,
      (Subgroup.centralizer {a}).map (MulAut.conj c).toMonoidHom = Subgroup.centralizer {b} ∧
      Nat.card (Subgroup.centralizer {a}) = Nat.card (Subgroup.centralizer {b})) ∧
    (∀ (n : ℕ) (σ τ : Perm (Fin n)), orderOf σ = σ.cycleType.lcm ∧
      (IsConj σ τ ↔ σ.cycleType = τ.cycleType)) ∧
    ¬ (∀ (n : ℕ) (σ τ : Perm (Fin n)), orderOf σ = orderOf τ → IsConj σ τ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : Perm (Fin 4) := swap 0 1
  let y : Perm (Fin 4) := swap 0 1 * swap 2 3
  have hx : orderOf x = 2 := orderOf_eq_prime (by decide) (by decide)
  have hy : orderOf y = 2 := orderOf_eq_prime (by decide) (by decide)
  have cx : x.cycleType = {2} := by
    have : x.IsSwap := ⟨0, 1, by decide, rfl⟩
    rw [this.isCycle.cycleType, Perm.card_supportFinset_eq_two.mpr this]
  have cy : y.cycleType = {2, 2} := by
    have h1 : (swap (0 : Fin 4) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
    have h2 : (swap (2 : Fin 4) 3).IsSwap := ⟨2, 3, by decide, rfl⟩
    have d : (swap (0 : Fin 4) 1).Disjoint (swap 2 3) := by
      intro z; revert z; decide
    change (swap (0 : Fin 4) 1 * swap 2 3).cycleType = _
    rw [d.cycleType_mul, h1.isCycle.cycleType, h2.isCycle.cycleType,
      Perm.card_supportFinset_eq_two.mpr h1, Perm.card_supportFinset_eq_two.mpr h2]
    rfl
  have nc : ¬ IsConj x y := by
    rw [Perm.isConj_iff_cycleType_eq, cx, cy]; decide
  have nx : Nat.card (Subgroup.centralizer ({x} : Set (Perm (Fin 4)))) = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g =>
      show g ∈ Subgroup.centralizer {x} ↔ g * x = x * g from Subgroup.mem_centralizer_singleton_iff),
      Nat.card_eq_fintype_card]
    decide +kernel
  have ny : Nat.card (Subgroup.centralizer ({y} : Set (Perm (Fin 4)))) = 8 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g =>
      show g ∈ Subgroup.centralizer {y} ↔ g * y = y * g from Subgroup.mem_centralizer_singleton_iff),
      Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨⟨x, y, rfl, rfl, hx, hy, nc, cx, cy, nx, ny⟩, ?_, ?_, fun h => ?_⟩
  · intro G _ a b hab
    obtain ⟨c, hc⟩ := isConj_iff.mp hab
    have hm : (Subgroup.centralizer {a}).map (MulAut.conj c).toMonoidHom =
        Subgroup.centralizer {b} := by
      ext g
      rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
        Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply, ← hc]
      change c⁻¹ * g * c * a = a * (c⁻¹ * g * c) ↔ g * (c * a * c⁻¹) = c * a * c⁻¹ * g
      constructor
      · intro h
        have := congrArg (fun z => c * z * c⁻¹) h
        simpa [mul_assoc] using this
      · intro h
        have := congrArg (fun z => c⁻¹ * z * c) h
        simpa [mul_assoc] using this
    refine ⟨c, hm, ?_⟩
    rw [← hm]
    exact (Subgroup.card_map_of_injective (MulAut.conj c).injective).symm
  · intro n σ τ
    exact ⟨(Perm.lcm_cycleType σ).symm, Perm.isConj_iff_cycleType_eq⟩
  · exact nc (h 4 x y (hx.trans hy.symm))

/-! ## A product of subgroups -/

open Pointwise in
/-- `grp.zoo.false-product-of-subgroups-is-a-subgroup.witness` -/
theorem productOfSubgroupsWitness :
    (∃ H K : Subgroup (Perm (Fin 3)),
      H = Subgroup.zpowers (swap 0 1) ∧ K = Subgroup.zpowers (swap 0 2) ∧
      (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) =
        {1, swap 0 1, swap 0 2, (finRotate 3)⁻¹} ∧
      Nat.card ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) : Set (Perm (Fin 3))) = 4 ∧
      (¬ ∃ S : Subgroup (Perm (Fin 3)),
        (S : Set (Perm (Fin 3))) = (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ∧
      swap 0 2 ∈ K ∧ swap 0 1 ∈ H ∧ swap 0 2 * swap 0 1 = finRotate 3 ∧
      finRotate 3 ∉ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3)))) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G),
      (∃ S : Subgroup G, (S : Set G) = (H : Set G) * (K : Set G)) ↔
        (K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G)) ∧
    ¬ (∀ (G : Type) [Group G] (H K : Subgroup G),
      ∃ S : Subgroup G, (S : Set G) = (H : Set G) * (K : Set G)) := by
  have mz : ∀ (t : Perm (Fin 3)), t * t = 1 → ∀ g, g ∈ Subgroup.zpowers t ↔ g = 1 ∨ g = t := by
    intro t ht g
    constructor
    · rintro ⟨n, rfl⟩
      have : t ^ (2 : ℤ) = 1 := by rw [zpow_two, ht]
      change t ^ n = 1 ∨ t ^ n = t
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; rw [zpow_mul, this, one_zpow]
      · right; rw [zpow_add, zpow_mul, this, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  let H : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1)
  let K : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 2)
  have hHK : (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) =
      {1, swap 0 1, swap 0 2, (finRotate 3)⁻¹} := by
    have hH : (H : Set (Perm (Fin 3))) = {1, swap 0 1} := by
      ext g; exact mz _ (by decide) g
    have hK : (K : Set (Perm (Fin 3))) = {1, swap 0 2} := by
      ext g; exact mz _ (by decide) g
    have m : swap (0 : Fin 3) 1 * swap 0 2 = (finRotate 3)⁻¹ := by decide
    rw [hH, hK]
    ext g
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, one_mul, mul_one, m]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hmem : finRotate 3 ∉ (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) := by
    rw [hHK, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have h2K : swap (0 : Fin 3) 2 ∈ K := Subgroup.mem_zpowers _
  have h1H : swap (0 : Fin 3) 1 ∈ H := Subgroup.mem_zpowers _
  have hm : swap (0 : Fin 3) 2 * swap 0 1 = finRotate 3 := by decide
  have nsub : ¬ ∃ S : Subgroup (Perm (Fin 3)),
      (S : Set (Perm (Fin 3))) = (H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) := by
    rintro ⟨S, hS⟩
    apply hmem
    rw [← hS, ← hm]
    refine mul_mem (show swap (0 : Fin 3) 2 ∈ (S : Set (Perm (Fin 3))) from ?_)
      (show swap (0 : Fin 3) 1 ∈ (S : Set (Perm (Fin 3))) from ?_)
    · rw [hS]; exact ⟨1, one_mem _, _, h2K, one_mul _⟩
    · rw [hS]; exact ⟨_, h1H, 1, one_mem _, mul_one _⟩
  have card4 : Nat.card ((H : Set (Perm (Fin 3))) * (K : Set (Perm (Fin 3))) :
      Set (Perm (Fin 3))) = 4 := by
    rw [hHK, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair]
    · decide
    · rw [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  refine ⟨⟨H, K, rfl, rfl, hHK, card4, nsub, h2K, h1H, hm, hmem⟩, ?_,
    fun h => nsub (h _ H K)⟩
  intro G _ H K
  constructor
  · rintro ⟨S, hS⟩
    rintro _ ⟨k, hk, h, hh, rfl⟩
    rw [← hS]
    refine mul_mem (show k ∈ (S : Set G) from ?_) (show h ∈ (S : Set G) from ?_)
    · rw [hS]; exact ⟨1, one_mem _, k, hk, one_mul _⟩
    · rw [hS]; exact ⟨h, hh, 1, one_mem _, mul_one _⟩
  · intro hc
    refine ⟨{ carrier := (H : Set G) * (K : Set G)
              one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one _⟩
              mul_mem' := ?_
              inv_mem' := ?_ }, rfl⟩
    · rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
      obtain ⟨h, hh, k, hk, e⟩ := hc (Set.mul_mem_mul hk₁ hh₂)
      refine ⟨h₁ * h, mul_mem hh₁ hh, k * k₂, mul_mem hk hk₂, ?_⟩
      change h * k = k₁ * h₂ at e
      change h₁ * h * (k * k₂) = h₁ * k₁ * (h₂ * k₂)
      rw [mul_assoc h₁, ← mul_assoc h, e]
      simp only [mul_assoc]
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      exact hc ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, (mul_inv_rev h k).symm⟩

/-! ## A proper quotient isomorphic to the group -/

/-- The Prüfer `p`-group inside `ℚ/ℤ`. -/
def Pruefer (p : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ k : ℕ, p ^ k • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [smul_add, pow_add, mul_smul (p ^ a) (p ^ b) y, hb, smul_zero, mul_comm, mul_smul, ha,
      smul_zero, add_zero]
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨a, by rw [smul_neg, ha, neg_zero]⟩

/-- `grp.zoo.false-proper-quotient-is-never-isomorphic-to-the-group.witness` -/
theorem properQuotientWitness :
    (∀ p : ℕ, p.Prime → ∃ μ : Pruefer p →+ Pruefer p,
      (∀ x, μ x = p • x) ∧ Function.Surjective μ ∧ ¬ Function.Injective μ ∧
      Nat.card μ.ker = p ∧
      (∃ l : Pruefer p, (l : AddCircle (1 : ℚ)) = (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) ∧
        μ.ker = AddSubgroup.zmultiples l) ∧
      Nonempty ((Pruefer p ⧸ μ.ker) ≃+ Pruefer p)) ∧
    (∀ n : ℕ, 0 < n → ∃ ν : Circle →* Circle, (∀ w, ν w = w ^ n) ∧ Function.Surjective ν ∧
      (∀ w, w ∈ ν.ker ↔ w ^ n = 1) ∧ Nonempty ((Circle ⧸ ν.ker) ≃* Circle)) ∧
    (∀ (G : Type) [Group G] [Finite G] (f : G →* G), Function.Surjective f →
      Function.Injective f) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], N ≠ ⊥ → IsEmpty ((G ⧸ N) ≃* G)) := by
  have P : ∀ p : ℕ, p.Prime → ∃ μ : Pruefer p →+ Pruefer p,
      (∀ x, μ x = p • x) ∧ Function.Surjective μ ∧ ¬ Function.Injective μ ∧
      Nat.card μ.ker = p ∧
      (∃ l : Pruefer p, (l : AddCircle (1 : ℚ)) = (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) ∧
        μ.ker = AddSubgroup.zmultiples l) ∧
      Nonempty ((Pruefer p ⧸ μ.ker) ≃+ Pruefer p) := by
    intro p hp
    have : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    let μ : Pruefer p →+ Pruefer p := nsmulAddMonoidHom p
    have surj : Function.Surjective μ := by
      rintro ⟨y, k, hk⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
      have h1 : p • (((q / p : ℚ)) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ)) := by
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ q hp0]
      refine ⟨⟨((q / p : ℚ) : AddCircle (1 : ℚ)), k + 1, ?_⟩, Subtype.ext h1⟩
      rw [pow_succ, mul_smul, h1]
      exact hk
    have ol : addOrderOf (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) = p :=
      AddCircle.addOrderOf_period_div hp.pos
    have pl : p • (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      have := addOrderOf_nsmul_eq_zero (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ))
      rwa [ol] at this
    let l : Pruefer p := ⟨(((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)), 1, by rw [pow_one]; exact pl⟩
    have ker : μ.ker = AddSubgroup.zmultiples l := by
      apply le_antisymm
      · rintro ⟨x, hx⟩ h
        have h' : p • x = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp h)
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
        change p • (q : AddCircle (1 : ℚ)) = 0 at h'
        rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h'
        obtain ⟨m, hm⟩ := h'
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, Subtype.ext ?_⟩
        change m • (((1 : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ))
        rw [← AddCircle.coe_zsmul]
        congr 1
        rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
        rw [zsmul_eq_mul]
        field_simp
        linear_combination hm
      · rw [AddSubgroup.zmultiples_le]
        exact Subtype.ext pl
    have kc : Nat.card μ.ker = p := by
      rw [ker, Nat.card_zmultiples, ← AddSubgroup.addOrderOf_coe]
      exact ol
    refine ⟨μ, fun _ => rfl, surj, ?_, kc, ⟨l, rfl, ker⟩,
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective μ surj⟩⟩
    intro inj
    have : Nat.card μ.ker = 1 := by
      rw [(AddMonoidHom.ker_eq_bot_iff μ).mpr inj, AddSubgroup.card_bot]
    exact hp.one_lt.ne' (kc.symm.trans this)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n hn
    have surj : Function.Surjective (powMonoidHom n : Circle →* Circle) := by
      intro w
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      refine ⟨Circle.exp (t / n), ?_⟩
      change Circle.exp (t / n) ^ n = Circle.exp t
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have h : ∀ m : ℕ, ∀ s : ℝ, Circle.exp s ^ m = Circle.exp (m * s) := by
        intro m s
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, ← Circle.exp_add]
          congr 1; push_cast; ring
      rw [h, mul_div_cancel₀ t hn']
    exact ⟨powMonoidHom n, fun _ => rfl, surj, fun _ => Iff.rfl,
      ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩⟩
  · intro G _ _ f hf
    exact Finite.injective_iff_surjective.mpr hf
  · intro h
    obtain ⟨μ, _, surj, ninj, _, _, _⟩ := P 2 Nat.prime_two
    let f : Multiplicative (Pruefer 2) →* Multiplicative (Pruefer 2) := AddMonoidHom.toMultiplicative μ
    have fs : Function.Surjective f := surj
    have ne : f.ker ≠ ⊥ := by
      intro hb
      exact ninj ((MonoidHom.ker_eq_bot_iff f).mp hb)
    exact (h (Multiplicative (Pruefer 2)) f.ker ne).false
      (QuotientGroup.quotientKerEquivOfSurjective f fs)

end Arche.Lessons.Sol.L8.B5
