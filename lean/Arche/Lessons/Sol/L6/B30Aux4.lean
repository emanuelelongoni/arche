import Arche.Lessons.Sol.L6.B30Aux3

/-! Helpers for `B30`: the unitriangular group of order 64. -/

namespace Arche.Lessons.Sol.L6.B30

open Subgroup Group
open scoped commutatorElement

-- One declaration at a time: the kernel evaluations here are too large to run side by side.
set_option Elab.async false

/-- `a, b, c` are the entries `12, 23, 34`, `d, e` the entries `13, 24`, `f` the entry `14`. -/
@[ext] structure W where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
  e : ZMod 2
  f : ZMod 2
  deriving DecidableEq

namespace U4

def equiv : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ≃ W :=
  ⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩,
    fun g => (g.a, g.b, g.c, g.d, g.e, g.f), fun _ => rfl, fun _ => rfl⟩
instance : Fintype W := Fintype.ofEquiv _ equiv
instance : Mul W := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d + x.a * y.b,
  x.e + y.e + x.b * y.c, x.f + y.f + x.a * y.e + x.d * y.c⟩⟩
instance : One W := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Inv W := ⟨fun x => ⟨x.a, x.b, x.c, x.d + x.a * x.b, x.e + x.b * x.c,
  x.f + x.a * x.e + x.d * x.c + x.a * x.b * x.c⟩⟩

lemma mul_def (x y : W) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d + x.a * y.b,
  x.e + y.e + x.b * y.c, x.f + y.f + x.a * y.e + x.d * y.c⟩ := rfl

instance : Group W := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp only [mul_def] <;> ring)
  (fun x => by
    have e : (1 : W) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
    ext <;> simp [mul_def, e])
  (fun x => by
    have : ∀ x : W, x⁻¹ * x = 1 := by decide +kernel
    exact this x)

lemma card : Nat.card W = 64 := by
  rw [← Nat.card_congr equiv]; simp

/-- The matrix of an element. -/
def toMat : W →* Matrix (Fin 4) (Fin 4) (ZMod 2) where
  toFun x := !![1, x.a, x.d, x.f; 0, 1, x.b, x.e; 0, 0, 1, x.c; 0, 0, 0, 1]
  map_one' := by decide
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, mul_def] <;> ring

lemma toMat_inj : Function.Injective toMat := by
  intro x y h
  have k := fun i j => congrFun (congrFun h i) j
  ext
  · exact k 0 1
  · exact k 1 2
  · exact k 2 3
  · exact k 0 2
  · exact k 1 3
  · exact k 0 3

lemma toMat_range (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    (∃ x, toMat x = M) ↔ (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  · rintro ⟨h1, h0⟩
    refine ⟨⟨M 0 1, M 1 2, M 2 3, M 0 2, M 1 3, M 0 3⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact (h1 _).symm
      | rfl
      | exact (h0 _ _ (by decide)).symm

/-! #### Computation with the numbers `0, …, 63` -/

def bit (n i : ℕ) : ZMod 2 := (((n >>> i) % 2 : ℕ) : ZMod 2)
def el (n : ℕ) : W := ⟨bit n 0, bit n 1, bit n 2, bit n 3, bit n 4, bit n 5⟩
def code (w : W) : ℕ := w.a.val + 2 * w.b.val + 4 * w.c.val + 8 * w.d.val + 16 * w.e.val + 32 * w.f.val
def mulN (a b : ℕ) : ℕ :=
  a ^^^ b ^^^ ((a &&& (b >>> 1) &&& 1) <<< 3) ^^^ (((a >>> 1) &&& (b >>> 2) &&& 1) <<< 4) ^^^
    ((((a &&& (b >>> 4)) ^^^ ((a >>> 3) &&& (b >>> 2))) &&& 1) <<< 5)
def invN (u : ℕ) : ℕ := mulN u (mulN u u)
def conjN (n u : ℕ) : ℕ := mulN (mulN (invN u) n) u

lemma el_code (w : W) : el (code w) = w := by
  have : ∀ w : W, el (code w) = w := by decide +kernel
  exact this w
lemma code_lt (w : W) : code w < 64 := by
  have : ∀ w : W, code w < 64 := by decide +kernel
  exact this w
lemma code_el {n : ℕ} (h : n < 64) : code (el n) = n := by
  have : ∀ n : Fin 64, code (el n.val) = n.val := by decide +kernel
  exact this ⟨n, h⟩
lemma code_mul (x y : W) : code (x * y) = mulN (code x) (code y) := by
  have : ∀ x y : W, code (x * y) = mulN (code x) (code y) := by decide +kernel
  exact this x y
lemma code_inv (x : W) : code x⁻¹ = invN (code x) := by
  have : ∀ x : W, code x⁻¹ = invN (code x) := by decide +kernel
  exact this x
lemma code_conj (n u : W) : code (u⁻¹ * n * u) = conjN (code n) (code u) := by
  rw [code_mul, code_mul, code_inv]; rfl
lemma code_one : code 1 = 0 := by decide

def force {α : Sort*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)
lemma force_eq {α : Sort*} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

def mk (p : ℕ → Bool) : ℕ := Nat.fold 64 (fun i _ m => if p i = true then m ||| 2 ^ i else m) 0
def full (S : ℕ) : Bool := (List.range 64).all fun n => S.testBit n
def cyc (g : ℕ) : ℕ := mk fun x => x == 0 || x == g || x == mulN g g || x == invN g
def nrm (S : ℕ) : ℕ :=
  force S fun S => mk fun u => (List.range 64).all fun n => !S.testBit n || S.testBit (conjN n u)

lemma testBit_fold (p : ℕ → Bool) (n i : ℕ) :
    (Nat.fold n (fun i _ m => if p i = true then m ||| 2 ^ i else m) 0).testBit i
      = (decide (i < n) && p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ]
    by_cases h : i = n
    · subst h
      cases hp : p i <;> simp [hp, ih]
    · have : decide (i < n + 1) = decide (i < n) := by
        rw [decide_eq_decide]; omega
      rw [this]
      cases hp : p n <;> simp [ih, Nat.testBit_two_pow, Ne.symm h]

lemma testBit_mk (p : ℕ → Bool) {i : ℕ} (h : i < 64) : (mk p).testBit i = p i := by
  rw [mk, testBit_fold]; simp [h]

def Rep (S : ℕ) (H : Subgroup W) : Prop := ∀ w, w ∈ H ↔ S.testBit (code w) = true

lemma rep_top {S : ℕ} {H : Subgroup W} (h : Rep S H) : H = ⊤ ↔ full S = true := by
  rw [full, List.all_eq_true]
  constructor
  · intro e n hn
    rw [List.mem_range] at hn
    have := (h (el n)).1 (e ▸ Subgroup.mem_top _)
    rwa [code_el hn] at this
  · intro e
    rw [eq_top_iff]
    intro w _
    exact (h w).2 (e _ (List.mem_range.2 (code_lt w)))

lemma rep_norm {S : ℕ} {H : Subgroup W} (h : Rep S H) : Rep (nrm S) (normalizer (H : Set W)) := by
  intro u
  rw [nrm, force_eq, testBit_mk _ (code_lt u), List.all_eq_true]
  have key : (∀ n ∈ H, u⁻¹ * n * u ∈ H) ↔
      ∀ n ∈ List.range 64, (!S.testBit n || S.testBit (conjN n (code u))) = true := by
    constructor
    · intro k n hn
      rw [List.mem_range] at hn
      by_cases hS : S.testBit n
      · have := (h _).1 (k (el n) ((h _).2 (by rwa [code_el hn])))
        rw [code_conj, code_el hn] at this
        simp [this]
      · simp [hS]
    · intro k n hn
      have := k (code n) (List.mem_range.2 (code_lt n))
      rw [(h n).1 hn] at this
      exact (h _).2 (by rw [code_conj]; simpa using this)
  rw [← key]
  constructor
  · intro hu n hn
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hu) n).1 hn
    simpa using this
  · intro k
    have : u⁻¹ ∈ normalizer (H : Set W) :=
      Subgroup.mem_normalizer_fintype (fun n hn => by simpa using k n hn)
    simpa using inv_mem this

lemma pow_four (g : W) : g ^ 4 = 1 := by
  have : ∀ g : W, g ^ 4 = 1 := by decide +kernel
  exact this g

lemma mem_zp (g w : W) : w ∈ zpowers g ↔ w = 1 ∨ w = g ∨ w = g * g ∨ w = g⁻¹ := by
  have h3 : g⁻¹ = g ^ 3 := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ]; exact pow_four g
  have hf : IsOfFinOrder g := isOfFinOrder_of_finite g
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := hf.mem_powers_iff_mem_zpowers.2 h
    change g ^ m = 1 ∨ g ^ m = g ∨ g ^ m = g * g ∨ g ^ m = g⁻¹
    rw [pow_eq_pow_mod m (pow_four g), h3]
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases this with e | e | e | e <;> simp [e, pow_two]
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
    · exact mul_mem (mem_zpowers _) (mem_zpowers _)
    · exact inv_mem (mem_zpowers _)

lemma code_inj {x y : W} : code x = code y ↔ x = y :=
  ⟨fun h => by rw [← el_code x, h, el_code], fun h => h ▸ rfl⟩

lemma rep_cyc (g : W) : Rep (cyc (code g)) (zpowers g) := by
  intro w
  rw [cyc, testBit_mk _ (code_lt w), mem_zp]
  simp only [Bool.or_eq_true, beq_iff_eq, ← code_mul, ← code_inv, ← code_one, code_inj, or_assoc]

lemma rep_tower (g : W) : ∀ j, Rep (nrm^[j] (cyc (code g))) (tower (zpowers g) j)
  | 0 => rep_cyc g
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact rep_norm (rep_tower g j)

def dC (g : ℕ) : ℕ :=
  force (nrm (cyc g)) fun T =>
    if full T then 1 else if (List.range 64).all fun u => T.testBit (conjN g u) then 2 else 3
def sC (g : ℕ) : ℕ :=
  force (nrm (cyc g)) fun T =>
    if full T then 1 else force (nrm T) fun T2 =>
      if full T2 then 2 else if full (nrm T2) then 3 else 4

def big (g : ℕ) : Bool := g &&& 7 == 3 || g &&& 7 == 6 || g &&& 7 == 7
def side (g : ℕ) : Bool := g &&& 7 == 1 || g &&& 7 == 4 || g &&& 7 == 5
def dE (g : ℕ) : ℕ := if g = 0 ∨ g = 32 then 1 else if big g then 3 else 2
def sE (g : ℕ) : ℕ :=
  if g = 0 ∨ g = 32 then 1 else if big g || (side g && mulN g g == 0) then 3 else 2

set_option maxHeartbeats 0 in
lemma profile_0 : ∀ k : Fin 8, dC (0 + k.val) = dE (0 + k.val) ∧ sC (0 + k.val) = sE (0 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_1 : ∀ k : Fin 8, dC (8 + k.val) = dE (8 + k.val) ∧ sC (8 + k.val) = sE (8 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_2 : ∀ k : Fin 8, dC (16 + k.val) = dE (16 + k.val) ∧ sC (16 + k.val) = sE (16 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_3 : ∀ k : Fin 8, dC (24 + k.val) = dE (24 + k.val) ∧ sC (24 + k.val) = sE (24 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_4 : ∀ k : Fin 8, dC (32 + k.val) = dE (32 + k.val) ∧ sC (32 + k.val) = sE (32 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_5 : ∀ k : Fin 8, dC (40 + k.val) = dE (40 + k.val) ∧ sC (40 + k.val) = sE (40 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_6 : ∀ k : Fin 8, dC (48 + k.val) = dE (48 + k.val) ∧ sC (48 + k.val) = sE (48 + k.val) := by
  decide +kernel
set_option maxHeartbeats 0 in
lemma profile_7 : ∀ k : Fin 8, dC (56 + k.val) = dE (56 + k.val) ∧ sC (56 + k.val) = sE (56 + k.val) := by
  decide +kernel

lemma profile {n : ℕ} (h : n < 64) : dC n = dE n ∧ sC n = sE n := by
  have e : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  have : n / 8 = 0 ∨ n / 8 = 1 ∨ n / 8 = 2 ∨ n / 8 = 3 ∨ n / 8 = 4 ∨ n / 8 = 5 ∨ n / 8 = 6 ∨
      n / 8 = 7 := by omega
  rcases this with q | q | q | q | q | q | q | q <;> rw [q] at e <;> rw [e]
  · exact profile_0 ⟨n % 8, by omega⟩
  · exact profile_1 ⟨n % 8, by omega⟩
  · exact profile_2 ⟨n % 8, by omega⟩
  · exact profile_3 ⟨n % 8, by omega⟩
  · exact profile_4 ⟨n % 8, by omega⟩
  · exact profile_5 ⟨n % 8, by omega⟩
  · exact profile_6 ⟨n % 8, by omega⟩
  · exact profile_7 ⟨n % 8, by omega⟩

/-! #### Subgroups given by conditions on the entries -/

def sub (p : W → Prop) (h1 : p 1) (hm : ∀ x y, p x → p y → p (x * y)) : Subgroup W where
  carrier := {w | p w}
  one_mem' := h1
  mul_mem' := hm _ _
  inv_mem' {x} hx := by
    have e : x⁻¹ = x * x * x := by
      apply inv_eq_of_mul_eq_one_left
      have := pow_four x
      simpa [pow_succ, mul_assoc] using this
    change p x⁻¹
    rw [e]
    exact hm _ _ (hm _ _ hx hx) hx

def K2 : Subgroup W := sub (fun w => w.a = 0 ∧ w.b = 0 ∧ w.c = 0) (by decide)
  (fun x y hx hy => ⟨by simp [mul_def, hx.1, hy.1], by simp [mul_def, hx.2.1, hy.2.1],
    by simp [mul_def, hx.2.2, hy.2.2]⟩)
def K1 : Subgroup W := sub (fun w => w.a = w.b ∧ w.c = 0) (by decide)
  (fun x y hx hy => ⟨by simp [mul_def, hx.1, hy.1], by simp [mul_def, hx.2, hy.2]⟩)
def Kx : Subgroup W := sub (fun w => w.a = w.b ∧ w.c = 0 ∧ w.e = 0) (by decide)
  (fun x y hx hy => ⟨by simp [mul_def, hx.1, hy.1], by simp [mul_def, hx.2.1, hy.2.1],
    by simp [mul_def, hx.2.1, hy.2.1, hx.2.2, hy.2.2]⟩)
def P1 : Subgroup W := sub (fun w => w.c = 0 ∧ w.e = 0) (by decide)
  (fun x y hx hy => ⟨by simp [mul_def, hx.1, hy.1], by simp [mul_def, hy.1, hx.2, hy.2]⟩)
def M1 : Subgroup W := sub (fun w => w.c = 0) (by decide)
  (fun x y (hx : x.c = 0) (hy : y.c = 0) => by simp [mul_def, hx, hy])
def Cw : Subgroup W := sub (fun w => w.b = 0 ∧ w.e = 0) (by decide)
  (fun x y hx hy => ⟨by simp [mul_def, hx.1, hy.1], by simp [mul_def, hx.1, hx.2, hy.2]⟩)
def M2 : Subgroup W := sub (fun w => w.b = 0) (by decide)
  (fun x y (hx : x.b = 0) (hy : y.b = 0) => by simp [mul_def, hx, hy])
def Row : Subgroup W := sub (fun w => w.b = 0 ∧ w.c = 0 ∧ w.e = 0) (by decide)
  (fun x y hx hy => ⟨by simp [mul_def, hx.1, hy.1], by simp [mul_def, hx.2.1, hy.2.1],
    by simp [mul_def, hx.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]⟩)

lemma card_sub (p : W → Prop) [DecidablePred p] (h1 hm) (n : ℕ)
    (h : (Finset.univ.filter p).card = n) : Nat.card (sub p h1 hm) = n := by
  classical
  rw [Nat.card_eq_fintype_card, ← h]
  exact Fintype.card_of_subtype _ (fun x => by simp [sub])

abbrev x : W := el 3
abbrev w : W := el 1
abbrev E12 : W := el 1
abbrev E23 : W := el 2
abbrev E34 : W := el 4
abbrev E13 : W := el 8
abbrev E24 : W := el 16
abbrev E14 : W := el 32

lemma comm_entries (p q : W) : (p * q * p⁻¹ * q⁻¹).a = 0 ∧ (p * q * p⁻¹ * q⁻¹).b = 0 ∧
    (p * q * p⁻¹ * q⁻¹).c = 0 ∧ (p * q * p⁻¹ * q⁻¹).d = p.a * q.b - q.a * p.b ∧
    (p * q * p⁻¹ * q⁻¹).e = p.b * q.c - q.b * p.c := by
  have h : (p * q * p⁻¹ * q⁻¹) * (q * p) = p * q := by group
  revert h
  generalize p * q * p⁻¹ * q⁻¹ = u
  intro h
  have ha : u.a + (q.a + p.a) = p.a + q.a := congrArg W.a h
  have hb : u.b + (q.b + p.b) = p.b + q.b := congrArg W.b h
  have hc : u.c + (q.c + p.c) = p.c + q.c := congrArg W.c h
  have hd : u.d + (q.d + p.d + q.a * p.b) + u.a * (q.b + p.b) = p.d + q.d + p.a * q.b :=
    congrArg W.d h
  have he : u.e + (q.e + p.e + q.b * p.c) + u.b * (q.c + p.c) = p.e + q.e + p.b * q.c :=
    congrArg W.e h
  have a0 : u.a = 0 := by linear_combination ha
  have b0 : u.b = 0 := by linear_combination hb
  have c0 : u.c = 0 := by linear_combination hc
  refine ⟨a0, b0, c0, ?_, ?_⟩
  · linear_combination hd - (q.b + p.b) * a0
  · linear_combination he - (q.c + p.c) * b0

lemma commutator_eq : _root_.commutator W = K2 := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    intro p _ q _
    have h := comm_entries p q
    exact show ⁅p, q⁆.a = 0 ∧ ⁅p, q⁆.b = 0 ∧ ⁅p, q⁆.c = 0 from ⟨h.1, h.2.1, h.2.2.1⟩
  · intro z hz
    have : ∀ z : W, z.a = 0 ∧ z.b = 0 ∧ z.c = 0 → ∃ i j k : Fin 2,
        z = ⁅E12, E23⁆ ^ (i : ℕ) * ⁅E23, E34⁆ ^ (j : ℕ) * ⁅E12, E24⁆ ^ (k : ℕ) := by decide +kernel
    obtain ⟨i, j, k, e⟩ := this z hz
    rw [e, _root_.commutator_def]
    exact mul_mem (mul_mem (pow_mem (commutator_mem_commutator (mem_top _) (mem_top _)) _)
      (pow_mem (commutator_mem_commutator (mem_top _) (mem_top _)) _))
      (pow_mem (commutator_mem_commutator (mem_top _) (mem_top _)) _)

lemma mem_center_W (u : W) :
    (∀ g : W, g * u = u * g) ↔ u.a = 0 ∧ u.b = 0 ∧ u.c = 0 ∧ u.d = 0 ∧ u.e = 0 := by
  constructor
  · intro h
    have d1 : E12.d + u.d + E12.a * u.b = u.d + E12.d + u.a * E12.b := congrArg W.d (h E12)
    have d2 : E23.d + u.d + E23.a * u.b = u.d + E23.d + u.a * E23.b := congrArg W.d (h E23)
    have e2 : E23.e + u.e + E23.b * u.c = u.e + E23.e + u.b * E23.c := congrArg W.e (h E23)
    have f1 : E12.f + u.f + E12.a * u.e + E12.d * u.c = u.f + E12.f + u.a * E12.e + u.d * E12.c :=
      congrArg W.f (h E12)
    have f3 : E34.f + u.f + E34.a * u.e + E34.d * u.c = u.f + E34.f + u.a * E34.e + u.d * E34.c :=
      congrArg W.f (h E34)
    have v : E12.a = 1 ∧ E12.b = 0 ∧ E12.c = 0 ∧ E12.d = 0 ∧ E12.e = 0 ∧ E12.f = 0 ∧
        E23.a = 0 ∧ E23.b = 1 ∧ E23.c = 0 ∧ E23.d = 0 ∧ E23.e = 0 ∧
        E34.a = 0 ∧ E34.c = 1 ∧ E34.d = 0 ∧ E34.e = 0 ∧ E34.f = 0 := by decide
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16⟩ := v
    rw [v1, v2, v4] at d1
    rw [v7, v8, v10] at d2
    rw [v8, v9, v11] at e2
    rw [v1, v3, v4, v5, v6] at f1
    rw [v12, v13, v14, v15, v16] at f3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -d2
    · linear_combination d1
    · linear_combination e2
    · linear_combination -f3
    · linear_combination f1
  · rintro ⟨a0, b0, c0, d0, e0⟩ g
    ext <;> simp only [mul_def, a0, b0, c0, d0, e0] <;> ring

lemma center_eq_E14 : center W = zpowers E14 := by
  refine center_eq _ ((mem_center_W _).2 (by decide)) 2 (fun z hz => ?_)
  have : ∀ z : W, z.a = 0 ∧ z.b = 0 ∧ z.c = 0 ∧ z.d = 0 ∧ z.e = 0 →
      ∃ k : Fin 2, z = E14 ^ (k : ℕ) := by decide +kernel
  exact this z ((mem_center_W _).1 hz)

lemma lcs2_eq : (⊤ : Subgroup W).lowerCentralSeries 2 = zpowers E14 := by
  rw [lcs_two, commutator_eq]
  apply le_antisymm
  · rw [commutator_le]
    intro p hp q _
    have hp' : p.a = 0 ∧ p.b = 0 ∧ p.c = 0 := hp
    have h := comm_entries p q
    rw [← center_eq_E14, mem_center_iff]
    refine (mem_center_W _).2 ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · exact h.2.2.2.1.trans (by rw [hp'.1, hp'.2.1]; ring)
    · exact h.2.2.2.2.trans (by rw [hp'.2.1, hp'.2.2]; ring)
  · rw [zpowers_le]
    have e : ⁅E13, E34⁆ = E14 := by decide +kernel
    rw [← e]
    exact commutator_mem_commutator (show E13.a = 0 ∧ E13.b = 0 ∧ E13.c = 0 by decide) (mem_top _)

lemma class3 : IsNilpotent W ∧ nilpotencyClass W = 3 := by
  refine class_eq_of_lcs (n := 2) ?_ ?_
  · rw [show (2 : ℕ) + 1 = 2 + 1 from rfl, Subgroup.lowerCentralSeries_succ,
      commutator_eq_bot_iff_le_centralizer, coe_top, centralizer_univ, lcs2_eq, center_eq_E14]
  · rw [lcs2_eq, Ne, zpowers_eq_bot]
    decide

lemma upper2 : upperCentralSeries W 2 = K2 := by
  ext z
  rw [show (2 : ℕ) = 1 + 1 from rfl, mem_upperCentralSeries_succ_iff]
  simp only [upperCentralSeries_one, mem_center_iff]
  change (∀ y : W, ∀ g : W, g * (z * y * z⁻¹ * y⁻¹) = (z * y * z⁻¹ * y⁻¹) * g) ↔
    z.a = 0 ∧ z.b = 0 ∧ z.c = 0
  simp only [mem_center_W]
  constructor
  · intro h
    have v : E12.a = 1 ∧ E12.b = 0 ∧ E23.a = 0 ∧ E23.b = 1 ∧ E23.c = 0 := by decide
    obtain ⟨v1, v2, v3, v4, v5⟩ := v
    have d1 := ((comm_entries z E12).2.2.2.1).symm.trans (h E12).2.2.2.1
    have d2 := ((comm_entries z E23).2.2.2.1).symm.trans (h E23).2.2.2.1
    have e2 := ((comm_entries z E23).2.2.2.2).symm.trans (h E23).2.2.2.2
    rw [v1, v2] at d1
    rw [v3, v4] at d2
    rw [v4, v5] at e2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination d2
    · linear_combination -d1
    · linear_combination -e2
  · rintro ⟨a0, b0, c0⟩ y
    have h := comm_entries z y
    refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
    · exact h.2.2.2.1.trans (by rw [a0, b0]; ring)
    · exact h.2.2.2.2.trans (by rw [b0, c0]; ring)

lemma chain3 (H : Subgroup W) : IsChain H 3 := by
  have := class3.1
  have h := (Astra.NilpotentNormaliserCondition1.Chains.lower H).1
  rw [class3.2] at h
  obtain ⟨mono, nor, h0, h3⟩ := h
  refine ⟨fun i => Astra.NilpotentNormaliserCondition1.Chains.L H (3 - i), ?_, ?_, fun i hi => ?_⟩
  · exact h3
  · exact h0
  · have e : 3 - i = (3 - (i + 1)) + 1 := by omega
    refine ⟨mono (by omega), ?_⟩
    have := (normal_subgroupOf_iff_le_normalizer (mono (Nat.le_succ _))).1 (nor (3 - (i + 1)))
    rw [Nat.succ_eq_add_one, ← e] at this
    exact this

lemma small_in_Z2 {G : Type*} [Group G] (C : Subgroup G) (h : C ≤ upperCentralSeries G 2) :
    IsChain C 2 := by
  rw [chain_two]
  intro g c hc
  have hz : g * c * g⁻¹ * c⁻¹ ∈ center G := by
    have := h hc
    rw [show (2 : ℕ) = 1 + 1 from rfl, mem_upperCentralSeries_succ_iff] at this
    have k := this g
    rw [upperCentralSeries_one] at k
    have e : g * c * g⁻¹ * c⁻¹ = (c * g * c⁻¹ * g⁻¹)⁻¹ := by group
    rw [e]; exact inv_mem k
  set z := g * c * g⁻¹ * c⁻¹ with hzdef
  have e : g * c * g⁻¹ = z * c := by rw [hzdef]; group
  rw [e]
  refine mul_mem ?_ (le_normalizer hc)
  refine Subgroup.mem_normalizer_iff.2 fun y => ?_
  have : z * y * z⁻¹ = y := by
    rw [← mem_center_iff.1 hz y, mul_inv_cancel_right]
  rw [this]

lemma not_top (g : W) : zpowers g ≠ ⊤ := by
  intro h
  have h1 : Nat.card (zpowers g) ≤ 4 := by
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by omega) (pow_four g)
  rw [h, card_top, card] at h1
  omega

lemma defect_steps (g : W) : HasDefect (zpowers g) (dE (code g)) ∧ Steps (zpowers g) (sE (code g)) := by
  obtain ⟨hd, hs⟩ := profile (code_lt g)
  rw [← hd, ← hs]
  have R := rep_tower g
  have t0 : tower (zpowers g) 0 ≠ ⊤ := not_top g
  have R1 : Rep (nrm (cyc (code g))) (tower (zpowers g) 1) := R 1
  have R2 : Rep (nrm (nrm (cyc (code g)))) (tower (zpowers g) 2) := R 2
  have R3 : Rep (nrm (nrm (nrm (cyc (code g))))) (tower (zpowers g) 3) := R 3
  have norm1 : (zpowers g).Normal ↔ full (nrm (cyc (code g))) = true := by
    rw [← rep_top R1]; exact normalizer_eq_top_iff.symm
  have conj2 : IsChain (zpowers g) 2 ↔
      ((List.range 64).all fun u => (nrm (cyc (code g))).testBit (conjN (code g) u)) = true := by
    rw [chain_two, List.all_eq_true]
    constructor
    · intro h u hu
      rw [List.mem_range] at hu
      have := (R1 _).1 (h (el u)⁻¹ g (mem_zpowers g))
      rwa [inv_inv, code_conj, code_el hu] at this
    · intro h a y hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      have := h (code a⁻¹) (List.mem_range.2 (code_lt _))
      rw [← code_conj, inv_inv] at this
      have := (R1 _).2 this
      rw [← conj_zpow]
      exact zpow_mem this k
  have c0 : ¬ IsChain (zpowers g) 0 := fun h => not_top g ((chain_zero _).1 h)
  have c12 : IsChain (zpowers g) 1 → IsChain (zpowers g) 2 := fun h => by
    have n := (chain_one _).1 h
    rw [chain_two]
    intro a y _
    rw [normalizer_eq_top_iff.2 n]; trivial
  constructor
  · unfold dC
    rw [force_eq]
    split_ifs with h1 h2
    · refine ⟨(chain_one _).2 (norm1.2 h1), fun e he => ?_⟩
      rcases e with _ | e
      · exact absurd he c0
      · omega
    · refine ⟨conj2.2 h2, fun e he => ?_⟩
      rcases e with _ | _ | e
      · exact absurd he c0
      · exact absurd (norm1.1 ((chain_one _).1 he)) h1
      · omega
    · refine ⟨chain3 _, fun e he => ?_⟩
      rcases e with _ | _ | _ | e
      · exact absurd he c0
      · exact absurd (conj2.1 (c12 he)) h2
      · exact absurd (conj2.1 he) h2
      · omega
  · unfold sC
    simp only [force_eq]
    have low : ∀ s : ℕ, (∀ t < s, tower (zpowers g) t ≠ ⊤) → tower (zpowers g) s = ⊤ →
        Steps (zpowers g) s := fun s h e =>
      ⟨e, fun t ht => not_lt.1 fun l => h t l ht⟩
    split_ifs with h1 h2 h3
    · refine low 1 (fun t ht => ?_) ((rep_top R1).2 h1)
      obtain rfl : t = 0 := by omega
      exact t0
    · refine low 2 (fun t ht => ?_) ((rep_top R2).2 h2)
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · exact t0
      · exact fun e => h1 ((rep_top R1).1 e)
    · refine low 3 (fun t ht => ?_) ((rep_top R3).2 h3)
      have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact t0
      · exact fun e => h1 ((rep_top R1).1 e)
      · exact fun e => h2 ((rep_top R2).1 e)
    · exfalso
      have s4 : sC (code g) = 4 := by
        unfold sC
        simp only [force_eq, if_neg h1, if_neg h2, if_neg h3]
      rw [s4] at hs
      unfold sE at hs
      split_ifs at hs <;> omega

lemma defect_unique {H : Subgroup W} {d e : ℕ} (h : HasDefect H d) (k : HasDefect H e) : d = e :=
  le_antisymm (h.2 _ k.1) (k.2 _ h.1)
lemma steps_unique {H : Subgroup W} {d e : ℕ} (h : Steps H d) (k : Steps H e) : d = e :=
  le_antisymm (h.2 _ k.1) (k.2 _ h.1)

lemma tower_sub (g : W) (j : ℕ) (p : W → Prop) (h1 hm)
    (h : ∀ u : W, (nrm^[j] (cyc (code g))).testBit (code u) = true ↔ p u) :
    tower (zpowers g) j = sub p h1 hm := by
  ext u
  exact (rep_tower g j u).trans (h u)

/-! #### The count of cyclic subgroups -/

def ordN (g : ℕ) : ℕ := if g = 0 then 1 else if mulN g g = 0 then 2 else 4

lemma order_el (g : W) : Nat.card (zpowers g) = ordN (code g) := by
  rw [Nat.card_zpowers, ordN]
  have z : ∀ u : W, code u = 0 ↔ u = 1 := fun u => by rw [← code_one, code_inj]
  rw [← code_mul]
  split_ifs with h1 h2
  · rw [(z _).1 h1, orderOf_one]
  · exact orderOf_eq_prime (by rw [pow_two]; exact (z _).1 h2) (fun e => h1 ((z _).2 e))
  · refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun e => h2 ((z _).2 ?_)) (pow_four g)
    simpa [pow_two] using e

lemma central_el (g : W) : zpowers g ≤ center W ↔ (code g = 0 ∨ code g = 32) := by
  rw [zpowers_le, mem_center_iff]
  have : ∀ g : W, (∀ u : W, u * g = g * u) ↔ (code g = 0 ∨ code g = 32) := by decide +kernel
  exact this g

lemma count (Q : Subgroup W → Prop) (q : ℕ → Prop) [DecidablePred q]
    (h : ∀ g : W, Q (zpowers g) ↔ q (code g)) (n : ℕ)
    (hn : ((Finset.range 64).filter fun g => g ≤ invN g ∧ q g).card = n) :
    Nat.card {C : Subgroup W // IsCyclic C ∧ Q C} = n := by
  have le : ∀ g ∈ (Finset.range 64).filter fun g => g ≤ invN g ∧ q g, g < 64 := fun g hg =>
    Finset.mem_range.1 (Finset.mem_filter.1 hg).1
  let f : ((Finset.range 64).filter fun g => g ≤ invN g ∧ q g) → {C : Subgroup W // IsCyclic C ∧ Q C} :=
    fun g => ⟨zpowers (el g.1), inferInstance, (h _).2 (by
      rw [code_el (le _ g.2)]; exact (Finset.mem_filter.1 g.2).2.2)⟩
  have inj : ∀ a b : W, code a ≤ invN (code a) → code b ≤ invN (code b) → zpowers a = zpowers b →
      a = b := by
    intro a b ha hb e
    rw [← code_inv] at ha hb
    have h1 := (mem_zp _ _).1 (e ▸ mem_zpowers b)
    have h2 := (mem_zp _ _).1 (e.symm ▸ mem_zpowers a)
    rcases h1 with h | h | h | h
    · rw [h, one_mul, inv_one] at h2
      rw [h]
      rcases h2 with k | k | k | k <;> exact k
    · exact h.symm
    · rcases h2 with k | k | k | k
      · rw [h, k, mul_one]
      · exact k
      · have k' : a = b ^ 2 := k.trans (pow_two b).symm
        have h' : b = a ^ 2 := h.trans (pow_two a).symm
        have a1 : a = 1 := by
          rw [h', ← pow_mul] at k'; exact k'.trans (pow_four a)
        rw [h, a1, one_mul]
      · have a3 : a * (a * a) = 1 := by
          rw [← h]; exact (congrArg (· * b) k).trans (inv_mul_cancel b)
        have a1 : a = 1 := by
          have := pow_four a
          rw [show a ^ 4 = a * (a * (a * a)) by simp [pow_succ, mul_assoc], a3, mul_one] at this
          exact this
        rw [h, a1, one_mul]
    · rw [h, inv_inv] at hb
      have : a = a⁻¹ := code_inj.1 (le_antisymm ha hb)
      rw [h, ← this]
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      have e' : zpowers (el a.1) = zpowers (el b.1) := congrArg Subtype.val e
      have := inj _ _ (by rw [code_el (le _ a.2)]; exact (Finset.mem_filter.1 a.2).2.1)
        (by rw [code_el (le _ b.2)]; exact (Finset.mem_filter.1 b.2).2.1) e'
      apply Subtype.ext
      rw [← code_el (le _ a.2), this, code_el (le _ b.2)]
    · rintro ⟨C, hC, hQ⟩
      obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).1 hC
      have key : ∀ u : W, code u ≤ invN (code u) → Q (zpowers u) → zpowers u = zpowers g →
          ∃ k, f k = ⟨zpowers g, hC, hQ⟩ := by
        intro u hu hq e
        refine ⟨⟨code u, Finset.mem_filter.2 ⟨Finset.mem_range.2 (code_lt u), hu, (h u).1 hq⟩⟩,
          Subtype.ext ?_⟩
        change zpowers (el (code u)) = zpowers g
        rw [el_code, e]
      by_cases hg : code g ≤ invN (code g)
      · exact key g hg hQ rfl
      · have e : zpowers g⁻¹ = zpowers g := zpowers_inv
        refine key g⁻¹ ?_ (e.symm ▸ hQ) e
        rw [← code_inv, inv_inv]
        rw [← code_inv] at hg
        omega
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe, hn]

end U4

end Arche.Lessons.Sol.L6.B30
