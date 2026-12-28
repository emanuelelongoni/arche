import Arche.Lessons.Sol.L6.B30Aux1

/-! Helpers for `B30`: models of groups of order 16. -/

namespace Arche.Lessons.Sol.L6.B30

open Subgroup Group
open scoped commutatorElement

/-! ### Groups of order 16 -/

@[ext] structure Tw {n m : ℕ} (χ : AddChar (ZMod m) (ZMod n)) where
  x : ZMod n
  y : ZMod m
  deriving DecidableEq

namespace Tw
variable {n m : ℕ} {χ : AddChar (ZMod m) (ZMod n)}

instance : Mul (Tw χ) := ⟨fun a b => ⟨a.x + χ a.y * b.x, a.y + b.y⟩⟩
instance : One (Tw χ) := ⟨⟨0, 0⟩⟩
instance : Inv (Tw χ) := ⟨fun a => ⟨-(χ (-a.y) * a.x), -a.y⟩⟩

lemma mul_def (a b : Tw χ) : a * b = ⟨a.x + χ a.y * b.x, a.y + b.y⟩ := rfl
lemma one_def : (1 : Tw χ) = ⟨0, 0⟩ := rfl

instance : Group (Tw χ) := Group.ofLeftAxioms
  (fun a b c => by
    ext
    · simp only [mul_def, AddChar.map_add_eq_mul]; ring
    · simp only [mul_def, add_assoc])
  (fun a => by ext <;> simp [mul_def, one_def])
  (fun a => by
    ext
    · change -(χ (-a.y) * a.x) + χ (-a.y) * a.x = 0; ring
    · exact neg_add_cancel a.y)

def equiv : ZMod n × ZMod m ≃ Tw χ :=
  ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.x, a.y), fun _ => rfl, fun _ => rfl⟩

instance [NeZero n] [NeZero m] : Fintype (Tw χ) := Fintype.ofEquiv _ equiv

lemma card [NeZero n] [NeZero m] : Nat.card (Tw χ) = n * m := by
  rw [← Nat.card_congr (equiv (χ := χ)), Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

end Tw

def chi (n m : ℕ) [NeZero m] (u : ZMod n) (h : ∀ a b : ZMod m, u ^ (a + b).val = u ^ a.val * u ^ b.val) :
    AddChar (ZMod m) (ZMod n) where
  toFun y := u ^ y.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' := h

def chiM : AddChar (ZMod 2) (ZMod 8) := chi 8 2 5 (by decide)
def chiS : AddChar (ZMod 2) (ZMod 8) := chi 8 2 3 (by decide)
def chiC : AddChar (ZMod 4) (ZMod 4) := chi 4 4 (-1) (by decide)

/-- The maps `x ↦ u^y x + b`. -/
def affine (χ : AddChar (ZMod 2) (ZMod 8)) : Tw χ →* Equiv.Perm (ZMod 8) where
  toFun a :=
    { toFun := fun t => χ a.y * t + a.x
      invFun := fun t => χ (-a.y) * (t - a.x)
      left_inv := fun t => by
        have : χ (-a.y) * χ a.y = 1 := by
          rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
        simp only [add_sub_cancel_right, ← mul_assoc, this, one_mul]
      right_inv := fun t => by
        have : χ a.y * χ (-a.y) = 1 := by
          rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
        simp only [← mul_assoc, this, one_mul, sub_add_cancel] }
  map_one' := by
    ext t
    change χ 0 * t + 0 = t
    simp
  map_mul' a b := by
    ext t
    change χ (a.y + b.y) * t + (a.x + χ a.y * b.x) = χ a.y * (χ b.y * t + b.x) + a.x
    rw [AddChar.map_add_eq_mul]; ring

lemma affine_inj (χ : AddChar (ZMod 2) (ZMod 8)) (hχ : χ 1 ≠ 1) : Function.Injective (affine χ) := by
  intro a b h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  change χ a.y * 0 + a.x = χ b.y * 0 + b.x at h0
  change χ a.y * 1 + a.x = χ b.y * 1 + b.x at h1
  simp at h0 h1
  have h2 : χ a.y = χ b.y := by rw [h0] at h1; exact add_right_cancel h1
  refine Tw.ext h0 ?_
  have : ∀ s t : ZMod 2, s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by decide
  rcases this a.y b.y with e | ⟨e, f⟩ | ⟨e, f⟩
  · exact e
  · rw [e, f, AddChar.map_zero_eq_one] at h2; exact absurd h2.symm hχ
  · rw [e, f, AddChar.map_zero_eq_one] at h2; exact absurd h2 hχ

def pw {G : Type*} [Monoid G] {n : ℕ} (r : G) (i : ZMod n) : G := r ^ i.val

lemma pw_add {G : Type*} [Monoid G] {n : ℕ} [NeZero n] {r : G} (h : r ^ n = 1) (i j : ZMod n) :
    pw r (i + j) = pw r i * pw r j := by
  rw [pw, pw, pw, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h]

lemma pw_neg {G : Type*} [Group G] {n : ℕ} [NeZero n] {r : G} (h : r ^ n = 1) (i : ZMod n) :
    pw r (-i) = (pw r i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pw_add h, neg_add_cancel]; simp [pw]

lemma semi {G : Type*} [Group G] {n : ℕ} [NeZero n] {r s : G} (h : r ^ n = 1)
    (rel : s⁻¹ * r * s = r⁻¹) (i : ZMod n) : pw r i * s = s * pw r (-i) := by
  have h1 : SemiconjBy s r⁻¹ r := by
    change s * r⁻¹ = r * s
    rw [← rel]; group
  have := (h1.pow_right i.val).eq
  rw [pw_neg h]
  simpa [pw, inv_pow] using this.symm

lemma c4_universal (G : Type*) [Group G] (a b : G) (ha : a ^ 4 = 1) (hb : b ^ 4 = 1)
    (rel : b⁻¹ * a * b = a⁻¹) : ∃ f : Tw chiC →* G, f ⟨1, 0⟩ = a ∧ f ⟨0, 1⟩ = b := by
  have ha' : a ^ (4 : ℕ) = 1 := ha
  have one : ∀ i : ZMod 4, b * pw a i = pw a (-i) * b := by
    intro i
    have := semi (s := b) ha' rel (-i)
    rw [neg_neg] at this
    exact this.symm
  have many : ∀ (k : ℕ) (i : ZMod 4), b ^ k * pw a i = pw a ((-1) ^ k * i) * b ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [pow_succ, mul_assoc, one, ← mul_assoc, ih, mul_assoc]
      congr 2
      ring
  refine ⟨MonoidHom.mk' (fun g => pw a g.x * pw b g.y) fun g h => ?_, ?_, ?_⟩
  · change pw a (g.x + (-1) ^ g.y.val * h.x) * pw b (g.y + h.y) =
      pw a g.x * pw b g.y * (pw a h.x * pw b h.y)
    rw [pw_add ha, pw_add hb, mul_assoc, mul_assoc, ← mul_assoc (pw b g.y),
      show pw b g.y * pw a h.x = pw a ((-1) ^ g.y.val * h.x) * pw b g.y from many _ _, mul_assoc]
  · change a ^ (1 : ZMod 4).val * b ^ (0 : ZMod 4).val = a
    rw [show (1 : ZMod 4).val = 1 from rfl]; simp
  · change a ^ (0 : ZMod 4).val * b ^ (1 : ZMod 4).val = b
    rw [show (1 : ZMod 4).val = 1 from rfl]; simp

lemma q16_universal (G : Type*) [Group G] (r s : G) (hr : r ^ 8 = 1) (hs : s ^ 2 = r ^ 4)
    (rel : s⁻¹ * r * s = r⁻¹) :
    ∃ f : QuaternionGroup 4 →* G, f (.a 1) = r ∧ f (.xa 0) = s := by
  have hr' : r ^ (2 * 4) = 1 := hr
  have key : ∀ i : ZMod (2 * 4), pw r i * s = s * pw r (-i) := fun i => semi hr' rel i
  have four : pw r ((4 : ℕ) : ZMod (2 * 4)) = s * s := by
    rw [← pow_two, hs]; rfl
  let f : QuaternionGroup 4 → G := fun g => match g with
    | .a i => pw r i
    | .xa i => s * pw r i
  refine ⟨MonoidHom.mk' f ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact pw_add hr' i j
    · change s * pw r (j - i) = pw r i * (s * pw r j)
      rw [← mul_assoc, key, mul_assoc, ← pw_add hr', sub_eq_neg_add]
    · change s * pw r (i + j) = s * pw r i * pw r j
      rw [pw_add hr', mul_assoc]
    · change pw r (((4 : ℕ) : ZMod (2 * 4)) + j - i) = s * pw r i * (s * pw r j)
      rw [mul_assoc, ← mul_assoc (pw r i), key, mul_assoc s, ← pw_add hr', ← mul_assoc, ← four,
        ← pw_add hr']
      congr 1
      ring
  · change r ^ (1 : ZMod 8).val = r
    rw [show (1 : ZMod 8).val = 1 from rfl, pow_one]
  · change s * r ^ (0 : ZMod 8).val = s
    simp

/-- `(k, a, b)` stands for `i^k X^a Z^b`. -/
@[ext] structure Pa where
  k : ZMod 4
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq

namespace Pa
def equiv : ZMod 4 × ZMod 2 × ZMod 2 ≃ Pa :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun g => (g.k, g.a, g.b), fun _ => rfl, fun _ => rfl⟩
instance : Fintype Pa := Fintype.ofEquiv _ equiv
instance : Mul Pa := ⟨fun g h => ⟨g.k + h.k + 2 * ((g.b.val * h.a.val : ℕ) : ZMod 4), g.a + h.a, g.b + h.b⟩⟩
instance : One Pa := ⟨⟨0, 0, 0⟩⟩
instance : Inv Pa := ⟨fun g => ⟨-g.k + 2 * ((g.b.val * g.a.val : ℕ) : ZMod 4), g.a, g.b⟩⟩
instance : Group Pa := Group.ofLeftAxioms (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma card : Nat.card Pa = 16 := by
  rw [← Nat.card_congr equiv]; simp
end Pa

section Mat
variable {R : Type*} [CommRing R]

def PX : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]
def PZ : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]
def PP (a b : ZMod 2) : Matrix (Fin 2) (Fin 2) R := PX ^ a.val * PZ ^ b.val

lemma PP_entries (a b : ZMod 2) : (PP a b : Matrix (Fin 2) (Fin 2) R) =
    if a = 0 then (if b = 0 then !![1, 0; 0, 1] else !![1, 0; 0, -1])
    else (if b = 0 then !![0, 1; 1, 0] else !![0, -1; 1, 0]) := by
  have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases this a with rfl | rfl <;> rcases this b with rfl | rfl <;>
    simp [PP, PX, PZ, ZMod.val_one, Matrix.one_fin_two]

lemma PP_mul (a b c d : ZMod 2) :
    (PP a b : Matrix (Fin 2) (Fin 2) R) * PP c d = (-1 : R) ^ (b.val * c.val) • PP (a + c) (b + d) := by
  have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases this a with rfl | rfl <;> rcases this b with rfl | rfl <;>
    rcases this c with rfl | rfl <;> rcases this d with rfl | rfl <;>
    simp [PP_entries, ZMod.val_one, two]

end Mat

open Complex in
def paMat : Pa →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := I ^ g.k.val • PP g.a g.b
  map_one' := by
    change I ^ (0 : ZMod 4).val • PP 0 0 = 1
    simp [PP]
  map_mul' g h := by
    change I ^ (g.k + h.k + 2 * ((g.b.val * h.a.val : ℕ) : ZMod 4)).val • PP (g.a + h.a) (g.b + h.b) =
      (I ^ g.k.val • PP g.a g.b) * (I ^ h.k.val • PP h.a h.b)
    have h4 : (I : ℂ) ^ 4 = 1 := I_pow_four
    have add : ∀ i j : ZMod 4, (I : ℂ) ^ (i + j).val = I ^ i.val * I ^ j.val := pw_add h4
    have sg : (I : ℂ) ^ (2 * ((g.b.val * h.a.val : ℕ) : ZMod 4)).val = (-1) ^ (g.b.val * h.a.val) := by
      have e : (2 * ((g.b.val * h.a.val : ℕ) : ZMod 4)).val = (2 * (g.b.val * h.a.val)) % 4 := by
        rw [← ZMod.val_natCast]; push_cast; rfl
      rw [e, ← pow_eq_pow_mod _ h4, pow_mul, I_sq]
    rw [add, add, sg, Matrix.smul_mul, Matrix.mul_smul, PP_mul]
    simp only [mul_smul]

lemma paMat_inj : Function.Injective paMat := by
  rw [injective_iff_map_eq_one]
  rintro ⟨k, a, b⟩ h
  change Complex.I ^ k.val • PP a b = 1 at h
  have h00 := congrFun (congrFun h 0) 0
  have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have four : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  have h11 := congrFun (congrFun h 1) 1
  rcases this a with rfl | rfl <;> rcases this b with rfl | rfl <;>
    simp [PP_entries, Matrix.smul_apply] at h00 h11
  · rcases four k with rfl | rfl | rfl | rfl
    · rfl
    all_goals
      exfalso
      simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.ext_iff] at h00
      all_goals norm_num at h00
  · rw [h00] at h11
    norm_num at h11

lemma range_units {M N : Type*} [Group M] [Monoid N] (f : M →* N) (S : Set M) (h : closure S = ⊤) :
    f.toHomUnits.range = closure (f.toHomUnits '' S) := by
  rw [MonoidHom.range_eq_map, ← h, MonoidHom.map_closure]

lemma pa_gen : closure ({⟨0, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 0⟩} : Set Pa) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have : ∀ g : Pa, ∃ k : Fin 4, ∃ a b : Fin 2,
      g = (⟨1, 0, 0⟩ : Pa) ^ (k : ℕ) * (⟨0, 1, 0⟩ : Pa) ^ (a : ℕ) * (⟨0, 0, 1⟩ : Pa) ^ (b : ℕ) := by
    decide +kernel
  obtain ⟨k, a, b, e⟩ := this g
  rw [e]
  exact mul_mem (mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _))
    (pow_mem (subset_closure (by simp)) _)

end Arche.Lessons.Sol.L6.B30
