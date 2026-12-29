import Mathlib

/-!
Certificates for the worked solutions of exercises 2 to 9 on central extensions.
-/

namespace Arche.Lessons.Sol.L5.B4

open Multiplicative Equiv
open scoped commutatorElement

abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-! ### Cyclic kernel and cyclic quotient -/

structure IsCentralExt {N G Q : Type*} [Group N] [Group G] [Group Q]
    (ι : N →* G) (π : G →* Q) : Prop where
  inj : Function.Injective ι
  surj : Function.Surjective π
  ker : π.ker = ι.range
  central : ι.range ≤ Subgroup.center G

theorem IsCentralExt.pi_iota {N G Q : Type*} [Group N] [Group G] [Group Q]
    {ι : N →* G} {π : G →* Q} (h : IsCentralExt ι π) (a : N) : π (ι a) = 1 := by
  have : ι a ∈ π.ker := by rw [h.ker]; exact ⟨a, rfl⟩
  exact this

theorem IsCentralExt.comm {N G Q : Type*} [Group N] [Group G] [Group Q]
    {ι : N →* G} {π : G →* Q} (h : IsCentralExt ι π) (a : N) (g : G) : Commute g (ι a) :=
  Subgroup.mem_center_iff.mp (h.central ⟨a, rfl⟩) g

theorem gen_pow {n : ℕ} [NeZero n] (q : C n) : (ofAdd (1 : ZMod n)) ^ q.toAdd.val = q := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

theorem lift_exists {m n : ℕ} {G : Type*} [Group G] {ι : C m →* G} {π : G →* C n}
    (h : IsCentralExt ι π) :
    ∃ u : G, π u = ofAdd 1 ∧ ∃ a : C m, u ^ n = ι a := by
  obtain ⟨u, hu⟩ := h.surj (ofAdd 1)
  have : u ^ n ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow, hu, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_self, ofAdd_zero]
  rw [h.ker] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨u, hu, a, ha.symm⟩

theorem decompose {m n : ℕ} [NeZero n] {G : Type*} [Group G] {ι : C m →* G} {π : G →* C n}
    (h : IsCentralExt ι π) {u : G} (hu : π u = ofAdd 1) (g : G) :
    ∃ b : C m, g = ι b * u ^ (π g).toAdd.val := by
  have : g * (u ^ (π g).toAdd.val)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hu, gen_pow, mul_inv_cancel]
  rw [h.ker] at this
  obtain ⟨b, hb⟩ := this
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

theorem split_of_pow {m n : ℕ} [NeZero n] {G : Type*} [Group G] {ι : C m →* G} {π : G →* C n}
    (h : IsCentralExt ι π) {u : G} (hu : π u = ofAdd 1) (hn : u ^ n = 1) :
    ∃ e : C m × C n ≃* G, (∀ a, e (a, 1) = ι a) ∧ (∀ p, π (e p) = p.2) ∧
      ∃ s : C n →* G, ∀ q, π (s q) = q := by
  have hmod : ∀ k : ℕ, u ^ (k % n) = u ^ k := fun k => (pow_eq_pow_mod k hn).symm
  let s : C n →* G := MonoidHom.mk' (fun q => u ^ q.toAdd.val) (fun x y => by
    rw [toAdd_mul, ZMod.val_add, hmod, pow_add])
  have hs : ∀ q, π (s q) = q := fun q => by
    change π (u ^ q.toAdd.val) = q
    rw [map_pow, hu, gen_pow]
  let f : C m × C n →* G := MonoidHom.mk' (fun p => ι p.1 * s p.2) (fun x y => by
    have hc : Commute (s x.2) (ι y.1) := h.comm _ _
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc, hc.left_comm])
  have hf : ∀ p, π (f p) = p.2 := fun p => by
    change π (ι p.1 * s p.2) = p.2
    rw [map_mul, h.pi_iota, one_mul, hs]
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro p hp
    have h2 : p.2 = 1 := by rw [← hf p, hp, map_one]
    have h1 : ι p.1 * s p.2 = 1 := hp
    rw [h2, map_one, mul_one] at h1
    exact Prod.ext (h.inj (by rw [h1]; exact (map_one ι).symm)) h2
  have surj : Function.Surjective f := fun g => by
    obtain ⟨b, hb⟩ := decompose h hu g
    exact ⟨(b, π g), hb.symm⟩
  refine ⟨MulEquiv.ofBijective f ⟨inj, surj⟩, fun a => ?_, hf, s, hs⟩
  change ι a * s 1 = ι a
  rw [map_one, mul_one]

/-- A lift of the generator, corrected by a kernel element, still lifts it and its `n`th power
is `ι (a * b ^ n)`. -/
theorem correct {m n : ℕ} {G : Type*} [Group G] {ι : C m →* G} {π : G →* C n}
    (h : IsCentralExt ι π) {u : G} (hu : π u = ofAdd 1) {a : C m} (ha : u ^ n = ι a) (b : C m) :
    π (u * ι b) = ofAdd 1 ∧ (u * ι b) ^ n = ι (a * b ^ n) := by
  refine ⟨by rw [map_mul, hu, h.pi_iota, mul_one], ?_⟩
  rw [(h.comm b u).mul_pow, ha, map_mul, map_pow]

def crt {m n k : ℕ} (hk : m * n = k) (hc : m.Coprime n) : C k ≃* C m × C n :=
  (AddEquiv.toMultiplicative (hk ▸ (ZMod.chineseRemainder hc).toAddEquiv :
    ZMod k ≃+ ZMod m × ZMod n)).trans (MulEquiv.prodMultiplicative _ _)

/-! ### Exercise 2 -/

/-- x.grp.extensions.central-extensions.02.solution -/
theorem ex02 :
    (∀ (G : Type*) [Group G] (ι : C 3 →* G) (π : G →* C 2), IsCentralExt ι π →
      ∃ e : C 3 × C 2 ≃* G, (∀ a, e (a, 1) = ι a) ∧ (∀ p, π (e p) = p.2) ∧
        (∃ s : C 2 →* G, ∀ q, π (s q) = q) ∧ Nonempty (G ≃* C 6)) ∧
    (∀ (G : Type*) [Group G] (ι : C 2 →* G), Function.Injective ι → ι.range.Normal →
      ι.range ≤ Subgroup.center G) ∧
    (∃ (ι : C 2 →* C 2 × Perm (Fin 3)) (π : C 2 × Perm (Fin 3) →* Perm (Fin 3)),
      IsCentralExt ι π ∧ (∃ s : Perm (Fin 3) →* C 2 × Perm (Fin 3), ∀ q, π (s q) = q) ∧
      ¬ ∀ x y : C 2 × Perm (Fin 3), x * y = y * x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ ι π h
    obtain ⟨u, hu, a, ha⟩ := lift_exists h
    obtain ⟨hv, hp⟩ := correct h hu ha a
    have h1 : ∀ a : C 3, a * a ^ 2 = 1 := by decide
    rw [h1 a, map_one] at hp
    obtain ⟨e, he1, he2, hs⟩ := split_of_pow h hv hp
    exact ⟨e, he1, he2, hs, ⟨e.symm.trans (crt (by norm_num : 3 * 2 = 6) (by norm_num)).symm⟩⟩
  · rintro G _ ι hι hn _ ⟨a, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    have two : ∀ b : C 2, b = 1 ∨ b = ofAdd 1 := by decide
    rcases two a with rfl | rfl
    · simp
    obtain ⟨b, hb⟩ := hn.conj_mem _ ⟨ofAdd 1, rfl⟩ g
    rcases two b with rfl | rfl
    · rw [map_one] at hb
      have : ι (ofAdd 1) = 1 := by
        have h2 := hb.symm
        rwa [conj_eq_one_iff] at h2
      rw [this, one_mul, mul_one]
    · exact (mul_inv_eq_iff_eq_mul.mp hb.symm)
  · refine ⟨MonoidHom.inl _ _, MonoidHom.snd _ _, ⟨?_, ?_, ?_, ?_⟩,
      ⟨MonoidHom.inr _ _, fun _ => rfl⟩, ?_⟩
    · exact fun a b hab => congrArg Prod.fst hab
    · exact fun q => ⟨(1, q), rfl⟩
    · ext ⟨a, q⟩
      constructor
      · intro hq
        exact ⟨a, Prod.ext rfl (Eq.symm hq)⟩
      · rintro ⟨b, hb⟩
        exact (congrArg Prod.snd hb).symm
    · rintro _ ⟨a, rfl⟩
      rw [Subgroup.mem_center_iff]
      rintro ⟨b, q⟩
      exact Prod.ext (mul_comm _ _) (by simp)
    · intro hc
      have := congrArg Prod.snd (hc (1, swap 0 1) (1, swap 1 2))
      revert this
      decide

/-! ### Exercise 3: the Heisenberg group -/

section Heis

variable (p : ℕ)

def mat (a b c : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) := !![1, a, c; 0, 1, b; 0, 0, 1]

theorem mat_mul (a b c a' b' c' : ZMod p) :
    mat p a b c * mat p a' b' c' = mat p (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem mat_zero : mat p 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

def unit (a b c : ZMod p) : (Matrix (Fin 3) (Fin 3) (ZMod p))ˣ where
  val := mat p a b c
  inv := mat p (-a) (-b) (a * b - c)
  val_inv := by
    rw [mat_mul, ← mat_zero p]; congr 1 <;> ring
  inv_val := by
    rw [mat_mul, ← mat_zero p]; congr 1 <;> ring

def Heis : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod p))ˣ where
  carrier := {u | ∃ a b c : ZMod p, u.val = mat p a b c}
  one_mem' := ⟨0, 0, 0, (mat_zero p).symm⟩
  mul_mem' := by
    rintro x y ⟨a, b, c, hx⟩ ⟨a', b', c', hy⟩
    exact ⟨_, _, _, by rw [Units.val_mul, hx, hy, mat_mul]⟩
  inv_mem' := by
    rintro x ⟨a, b, c, hx⟩
    have : x = unit p a b c := Units.ext hx
    subst this
    exact ⟨_, _, _, rfl⟩

def M (a b c : ZMod p) : Heis p := ⟨unit p a b c, a, b, c, rfl⟩

theorem M_mul (a b c a' b' c' : ZMod p) :
    M p a b c * M p a' b' c' = M p (a + a') (b + b') (c + c' + a * b') :=
  Subtype.ext (Units.ext (mat_mul p _ _ _ _ _ _))

theorem M_one : M p 0 0 0 = 1 := Subtype.ext (Units.ext (mat_zero p))

theorem M_surj (g : Heis p) : ∃ a b c, g = M p a b c := by
  obtain ⟨a, b, c, h⟩ := g.2
  exact ⟨a, b, c, Subtype.ext (Units.ext h)⟩

theorem M_inj {a b c a' b' c' : ZMod p} (h : M p a b c = M p a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h' : mat p a b c = mat p a' b' c' := congrArg (fun g : Heis p => g.1.val) h
  refine ⟨?_, ?_, ?_⟩
  · simpa [mat] using congrFun (congrFun h' 0) 1
  · simpa [mat] using congrFun (congrFun h' 1) 2
  · simpa [mat] using congrFun (congrFun h' 0) 2

theorem M_comm (a b c a' b' c' : ZMod p) :
    ⁅M p a b c, M p a' b' c'⁆ = M p 0 0 (a * b' - a' * b) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc, M_mul,
    M_mul, M_mul]
  congr 1 <;> ring

theorem M_center (a b c : ZMod p) [Fact p.Prime] :
    M p a b c ∈ Subgroup.center (Heis p) ↔ a = 0 ∧ b = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have h1 := h (M p 1 0 0)
    have h2 := h (M p 0 1 0)
    rw [M_mul, M_mul] at h1 h2
    have e1 := (M_inj p h1).2.2
    have e2 := (M_inj p h2).2.2
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] at e1 e2
    exact ⟨by simpa using e2.symm, by simpa using e1⟩
  · rintro ⟨rfl, rfl⟩ g
    obtain ⟨x, y, z, rfl⟩ := M_surj p g
    rw [M_mul, M_mul]
    congr 1 <;> ring

noncomputable def proj : Heis p →* Multiplicative (ZMod p × ZMod p) :=
  MonoidHom.mk' (fun g => ofAdd (g.1.val 0 1, g.1.val 1 2)) (fun x y => by
    obtain ⟨a, b, c, rfl⟩ := M_surj p x
    obtain ⟨a', b', c', rfl⟩ := M_surj p y
    rw [M_mul]
    simp [M, unit, mat, ← ofAdd_add])

theorem proj_M (a b c : ZMod p) : proj p (M p a b c) = ofAdd (a, b) := by
  simp [proj, M, unit, mat]

theorem proj_surj : Function.Surjective (proj p) := fun x =>
  ⟨M p x.toAdd.1 x.toAdd.2 0, by rw [proj_M]; rfl⟩

theorem proj_ker [Fact p.Prime] : (proj p).ker = Subgroup.center (Heis p) := by
  ext g
  obtain ⟨a, b, c, rfl⟩ := M_surj p g
  rw [MonoidHom.mem_ker, proj_M, M_center, ofAdd_eq_one, Prod.mk_eq_zero]

/-- x.grp.extensions.central-extensions.03.solution -/
theorem ex03 [Fact p.Prime] :
    (∀ g : Heis p, g ∈ Subgroup.center (Heis p) ↔ ∃ c, g = M p 0 0 c) ∧
    Function.Injective (fun c => M p 0 0 c) ∧
    (∀ c c', M p 0 0 c * M p 0 0 c' = M p 0 0 (c + c')) ∧
    (∃ e : Heis p ⧸ Subgroup.center (Heis p) ≃* Multiplicative (ZMod p × ZMod p),
      ∀ a b c, e (QuotientGroup.mk (M p a b c)) = ofAdd (a, b)) ∧
    (∀ a b c a' b' c', ⁅M p a b c, M p a' b' c'⁆ = M p 0 0 (a * b' - a' * b)) ∧
    ¬ ∀ x y : Heis p, x * y = y * x := by
  refine ⟨fun g => ?_, fun c c' h => (M_inj p h).2.2, fun c c' => ?_, ?_, M_comm p, ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := M_surj p g
    rw [M_center]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨d, hd⟩
      exact ⟨(M_inj p hd).1, (M_inj p hd).2.1⟩
  · rw [M_mul]; congr 1 <;> ring
  · refine ⟨(QuotientGroup.quotientMulEquivOfEq (proj_ker p).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (proj p) (proj_surj p)), fun a b c => ?_⟩
    exact proj_M p a b c
  · intro h
    have h1 := h (M p 1 0 0) (M p 0 1 0)
    rw [M_mul, M_mul] at h1
    have := (M_inj p h1).2.2
    simp at this

end Heis

/-! ### Exercise 4: forms on D4 and Q8 -/

def r : Perm (Fin 4) := finRotate 4
def s : Perm (Fin 4) := swap 1 3

def D : Subgroup (Perm (Fin 4)) where
  carrier := {g | ∃ i : Fin 4, ∃ j : Fin 2, g = r ^ i.val * s ^ j.val}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro x y ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    revert i j k l
    decide +kernel
  inv_mem' := by
    rintro x ⟨i, j, rfl⟩
    revert i j
    decide +kernel

instance : DecidablePred (· ∈ D) := fun g =>
  inferInstanceAs (Decidable (∃ i : Fin 4, ∃ j : Fin 2, g = r ^ i.val * s ^ j.val))

def rD : D := ⟨r, 1, 0, by simp⟩
def sD : D := ⟨s, 0, 1, by simp⟩

theorem D_gen : D = Subgroup.closure {r, s} := by
  apply le_antisymm
  · rintro g ⟨i, j, rfl⟩
    exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
      (pow_mem (Subgroup.subset_closure (by simp)) _)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact rD.2
    · exact sD.2

abbrev V := ZMod 2 × ZMod 2

/-- `f` identifies the quotient of `G` by its centre with `F_2^2`. -/
def Ident {G : Type*} [Group G] (f : G →* Multiplicative V) : Prop :=
  Function.Surjective f ∧ f.ker = Subgroup.center G

/-- `q` is the form given by squares of lifts, `z` being the non-trivial central element. -/
def IsForm {G : Type*} [Group G] (z : G) (f : G →* Multiplicative V) (q : ZMod 2 → ZMod 2 → ZMod 2) :
    Prop := ∀ g : G, g ^ 2 = z ^ (q (f g).toAdd.1 (f g).toAdd.2).val

theorem D_center : ∀ g : D, g ∈ Subgroup.center D ↔ g = 1 ∨ g = rD ^ 2 := by
  simp only [Subgroup.mem_center_iff]
  decide +kernel

def f0 : D →* Multiplicative V :=
  MonoidHom.mk' (fun g => ofAdd (((g.1 0).val : ZMod 2), if g.1 1 = g.1 0 + 1 then 0 else 1))
    (by decide +kernel)

theorem f0_ident : Ident f0 := by
  have surj : ∀ x : Multiplicative V, ∃ g, f0 g = x := by decide +kernel
  have ker : ∀ g : D, f0 g = 1 ↔ g = 1 ∨ g = rD ^ 2 := by decide +kernel
  exact ⟨surj, by ext g; rw [MonoidHom.mem_ker, ker, D_center]⟩

def twist (φ : V →+ V) : D →* Multiplicative V := (AddMonoidHom.toMultiplicative φ).comp f0

theorem twist_ident (φ : V →+ V) (hφ : Function.Bijective φ) : Ident (twist φ) := by
  refine ⟨hφ.2.comp f0_ident.1, ?_⟩
  rw [← f0_ident.2]
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  change ofAdd (φ (f0 g).toAdd) = 1 ↔ _
  rw [ofAdd_eq_one, map_eq_zero_iff φ hφ.1, toAdd_eq_zero]

def swapV : V →+ V := AddMonoidHom.mk' (fun x => (x.2, x.1)) (by decide)
def shearV : V →+ V := AddMonoidHom.mk' (fun x => (x.1 + x.2, x.1)) (by decide)

def qi : QuaternionGroup 2 := .a 1
def qj : QuaternionGroup 2 := .xa 0

def f8 : QuaternionGroup 2 →* Multiplicative V :=
  MonoidHom.mk' (fun g => match g with
    | .a k => ofAdd (((show ZMod 4 from k).val : ZMod 2), 0)
    | .xa k => ofAdd (((show ZMod 4 from k).val : ZMod 2), 1))
    (by decide +kernel)

theorem Q_center : ∀ g : QuaternionGroup 2,
    g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = 1 ∨ g = qi ^ 2 := by
  simp only [Subgroup.mem_center_iff]
  decide +kernel

theorem f8_ident : Ident f8 := by
  have surj : ∀ x : Multiplicative V, ∃ g, f8 g = x := by decide +kernel
  have ker : ∀ g, f8 g = 1 ↔ g = 1 ∨ g = qi ^ 2 := by decide +kernel
  exact ⟨surj, by ext g; rw [MonoidHom.mem_ker, ker, Q_center]⟩

theorem Q_all (f : QuaternionGroup 2 →* Multiplicative V) (hf : Ident f) :
    IsForm (qi ^ 2) f (fun x y => x + y + x * y) := by
  intro g
  have hk : f g = 1 ↔ g = 1 ∨ g = qi ^ 2 := by
    rw [← MonoidHom.mem_ker, hf.2, Q_center]
  have sq : ∀ g : QuaternionGroup 2, g ^ 2 = if g = 1 ∨ g = qi ^ 2 then 1 else qi ^ 2 := by
    decide +kernel
  have val : ∀ x : Multiplicative V,
      (x.toAdd.1 + x.toAdd.2 + x.toAdd.1 * x.toAdd.2).val = if x = 1 then 0 else 1 := by decide
  rw [sq, val]
  simp only [← hk]
  split <;> simp

/-- x.grp.extensions.central-extensions.04.solution -/
theorem ex04 :
    D = Subgroup.closure {r, s} ∧ (∀ g : D, g ∈ Subgroup.center D ↔ g = 1 ∨ g = rD ^ 2) ∧
    (∃ f : D →* Multiplicative V, Ident f ∧ f rD = ofAdd (1, 0) ∧ f sD = ofAdd (0, 1) ∧
      IsForm (rD ^ 2) f (fun x y => x + x * y)) ∧
    (∃ f : D →* Multiplicative V, Ident f ∧ f rD = ofAdd (0, 1) ∧ f sD = ofAdd (1, 0) ∧
      IsForm (rD ^ 2) f (fun x y => y + x * y)) ∧
    (∃ f : D →* Multiplicative V, Ident f ∧ f rD = ofAdd (1, 1) ∧ f sD = ofAdd (1, 0) ∧
      IsForm (rD ^ 2) f (fun x y => x * y)) ∧
    (∃ f : QuaternionGroup 2 →* Multiplicative V, Ident f ∧ f qi = ofAdd (1, 0) ∧
      f qj = ofAdd (0, 1)) ∧
    (∀ f : QuaternionGroup 2 →* Multiplicative V, Ident f →
      IsForm (qi ^ 2) f (fun x y => x + y + x * y)) ∧
    IsEmpty (D ≃* QuaternionGroup 2) := by
  refine ⟨D_gen, D_center, ⟨f0, f0_ident, by decide, by decide, ?_⟩,
    ⟨twist swapV, twist_ident _ ?_, by decide, by decide, ?_⟩,
    ⟨twist shearV, twist_ident _ ?_, by decide, by decide, ?_⟩,
    ⟨f8, f8_ident, by decide, by decide⟩, Q_all, ⟨fun e => ?_⟩⟩
  · unfold IsForm; decide +kernel
  · exact Finite.injective_iff_bijective.mp (by unfold Function.Injective; decide)
  · unfold IsForm; decide +kernel
  · exact Finite.injective_iff_bijective.mp (by unfold Function.Injective; decide)
  · unfold IsForm; decide +kernel
  · have h1 : ∀ x y : QuaternionGroup 2, x ^ 2 = 1 → y ^ 2 = 1 → x = y ∨ x = 1 ∨ y = 1 := by
      decide +kernel
    have h2 : sD ^ 2 = 1 := by decide +kernel
    have h3 : (rD ^ 2) ^ 2 = 1 := by decide +kernel
    rcases h1 (e sD) (e (rD ^ 2)) (by rw [← map_pow, h2, map_one])
      (by rw [← map_pow, h3, map_one]) with h | h | h
    · exact absurd (e.injective h) (by decide +kernel)
    · exact absurd (e.injective (h.trans (map_one e).symm)) (by decide +kernel)
    · exact absurd (e.injective (h.trans (map_one e).symm)) (by decide +kernel)

/-! ### Exercise 5 -/

def i6 : C 6 →* C 24 :=
  MonoidHom.mk' (fun a => ofAdd (4 * (a.toAdd.val : ZMod 24))) (by decide)

def p24 : C 24 →* C 4 :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 4 ∣ 24) (ZMod 4)).toAddMonoidHom

theorem E0 : IsCentralExt (MonoidHom.inl (C 6) (C 4)) (MonoidHom.snd (C 6) (C 4)) := by
  refine ⟨fun a b h => congrArg Prod.fst h, fun q => ⟨(1, q), rfl⟩, ?_, ?_⟩
  · ext ⟨a, q⟩
    constructor
    · intro hq
      exact ⟨a, Prod.ext rfl (Eq.symm hq)⟩
    · rintro ⟨b, hb⟩
      exact (congrArg Prod.snd hb).symm
  · intro x _
    exact Subgroup.mem_center_iff.mpr fun g => mul_comm _ _

theorem E1 : IsCentralExt i6 p24 := by
  have h1 : ∀ a b, i6 a = i6 b → a = b := by decide
  have h2 : ∀ q, ∃ g, p24 g = q := by decide
  have h3 : ∀ g, p24 g = 1 ↔ ∃ a, i6 a = g := by decide
  refine ⟨h1, h2, by ext g; exact h3 g, fun x _ => ?_⟩
  exact Subgroup.mem_center_iff.mpr fun g => mul_comm _ _

/-- x.grp.extensions.central-extensions.05.solution -/
theorem ex05 :
    IsCentralExt (MonoidHom.inl (C 6) (C 4)) (MonoidHom.snd (C 6) (C 4)) ∧ IsCentralExt i6 p24 ∧
    (∀ (G : Type*) [Group G] (ι : C 6 →* G) (π : G →* C 4), IsCentralExt ι π →
      (∃ e : C 6 × C 4 ≃* G, (∀ a, e (a, 1) = ι a) ∧ ∀ p, π (e p) = p.2) ∨
      (∃ e : C 24 ≃* G, (∀ a, e (i6 a) = ι a) ∧ ∀ x, π (e x) = p24 x)) ∧
    Nonempty (C 6 × C 4 ≃* C 12 × C 2) ∧ ¬ IsCyclic (C 6 × C 4) ∧
    IsEmpty (C 6 × C 4 ≃* C 24) := by
  have pow12 : ∀ x : C 6 × C 4, x ^ 12 = 1 := by decide
  have no : IsEmpty (C 6 × C 4 ≃* C 24) := ⟨fun e => by
    have h : (e.symm (ofAdd (1 : ZMod 24))) ^ 12 = 1 := pow12 _
    have := congrArg e h
    rw [map_pow, e.apply_symm_apply, map_one e] at this
    have no : (ofAdd (1 : ZMod 24)) ^ 12 ≠ 1 := by decide
    exact no this⟩
  refine ⟨E0, E1, ?_, ?_, ?_, no⟩
  · intro G _ ι π h
    obtain ⟨u, hu, a, ha⟩ := lift_exists h
    have red : ∀ a : C 6, ∃ b : C 6, a * b ^ 4 = 1 ∨ a * b ^ 4 = ofAdd 1 := by decide
    obtain ⟨b, hb⟩ := red a
    obtain ⟨hv, hp⟩ := correct h hu ha b
    set v := u * ι b
    rcases hb with hb | hb
    · rw [hb, map_one] at hp
      obtain ⟨e, he1, he2, _⟩ := split_of_pow h hv hp
      exact Or.inl ⟨e, he1, he2⟩
    · rw [hb] at hp
      right
      have h24 : v ^ 24 = 1 := by
        rw [show 24 = 4 * 6 from rfl, pow_mul, hp, ← map_pow,
          show (ofAdd (1 : ZMod 6)) ^ 6 = 1 by decide, map_one]
      have hmod : ∀ k : ℕ, v ^ (k % 24) = v ^ k := fun k => (pow_eq_pow_mod k h24).symm
      let f : C 24 →* G := MonoidHom.mk' (fun q => v ^ q.toAdd.val) (fun x y => by
        rw [toAdd_mul, ZMod.val_add, hmod, pow_add])
      have hi : ∀ a, f (i6 a) = ι a := fun a => by
        have e1 : (i6 a).toAdd.val = 4 * a.toAdd.val := by revert a; decide
        change v ^ (i6 a).toAdd.val = ι a
        rw [e1, pow_mul, hp, ← map_pow, gen_pow]
      have surj : Function.Surjective f := fun g => by
        obtain ⟨c, hc⟩ := decompose h hv g
        refine ⟨i6 c * ofAdd ((π g).toAdd.val : ZMod 24), ?_⟩
        have hk : (ofAdd ((π g).toAdd.val : ZMod 24)).toAdd.val = (π g).toAdd.val := by
          rw [toAdd_ofAdd, ZMod.val_natCast_of_lt
            (lt_of_lt_of_le (ZMod.val_lt _) (by norm_num))]
        rw [map_mul, hi]
        change ι c * v ^ (ofAdd ((π g).toAdd.val : ZMod 24)).toAdd.val = g
        rw [hk]
        exact hc.symm
      have inj : Function.Injective f := by
        rw [injective_iff_map_eq_one]
        intro q hq
        have h1 : π (f q) = p24 q := by
          change π (v ^ q.toAdd.val) = p24 q
          rw [map_pow, hv]
          have h2 : ∀ q : C 24, (ofAdd (1 : ZMod 4)) ^ q.toAdd.val = p24 q := by decide
          exact h2 q
        rw [hq, map_one] at h1
        obtain ⟨c, hc⟩ : ∃ c, i6 c = q := by
          have : q ∈ p24.ker := h1.symm
          rwa [E1.ker] at this
        rw [← hc, hi] at hq
        rw [← hc, h.inj (hq.trans (map_one ι).symm), map_one]
      refine ⟨MulEquiv.ofBijective f ⟨inj, surj⟩, hi, fun x => ?_⟩
      change π (v ^ x.toAdd.val) = p24 x
      rw [map_pow, hv]
      revert x; decide
  · exact ⟨(((crt (by norm_num : 3 * 2 = 6) (by norm_num)).prodCongr (MulEquiv.refl (C 4))).trans
      ((MulEquiv.prodAssoc.trans ((MulEquiv.refl (C 3)).prodCongr MulEquiv.prodComm)).trans
        MulEquiv.prodAssoc.symm)).trans
      ((crt (by norm_num : 3 * 4 = 12) (by norm_num)).symm.prodCongr (MulEquiv.refl (C 2)))⟩
  · intro hc
    obtain ⟨g, hg⟩ := hc.exists_generator
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    have h2 := orderOf_le_of_pow_eq_one (by norm_num : 0 < 12) (pow12 g)
    rw [h1, Nat.card_eq_fintype_card] at h2
    exact absurd h2 (by decide)

/-! ### Exercise 6 -/

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def vec : Fin 4 → Fin 2 → ZMod 3 := ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

def lineOf (v : Fin 2 → ZMod 3) : Fin 4 :=
  if v 1 = 0 then 0 else if v 0 = 0 then 1 else if v 0 = v 1 then 2 else 3

def act (g : SL) (i : Fin 4) : Fin 4 := lineOf (g.1.mulVec (vec i))

theorem act_inv : ∀ (g : SL) i, act g⁻¹ (act g i) = i ∧ act g (act g⁻¹ i) = i := by
  decide +kernel

def perm (g : SL) : Perm (Fin 4) :=
  ⟨act g, act g⁻¹, fun i => (act_inv g i).1, fun i => (act_inv g i).2⟩

theorem perm_even : ∀ g : SL, Perm.sign (perm g) = 1 := by decide +kernel

theorem act_mul : ∀ (g h : SL) i, act (g * h) i = act g (act h i) := by decide +kernel

def pi6 : SL →* alternatingGroup (Fin 4) :=
  MonoidHom.mk' (fun g => ⟨perm g, Perm.mem_alternatingGroup.mpr (perm_even g)⟩)
    (fun g h => Subtype.ext (Equiv.ext (act_mul g h)))

def i2 : C 2 →* SL := MonoidHom.mk' (fun a => if a = 1 then 1 else -1) (by decide +kernel)

theorem E6 : IsCentralExt i2 pi6 := by
  have h1 : ∀ a b, i2 a = i2 b → a = b := by decide +kernel
  have h2 : ∀ q, ∃ g, pi6 g = q := by decide +kernel
  have h3 : ∀ g, pi6 g = 1 ↔ ∃ a, i2 a = g := by decide +kernel
  have h4 : ∀ a g, g * i2 a = i2 a * g := by decide +kernel
  refine ⟨h1, h2, by ext g; exact h3 g, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact Subgroup.mem_center_iff.mpr (h4 a)

theorem E6_nonsplit : ¬ ∃ t : alternatingGroup (Fin 4) →* SL, ∀ q, pi6 (t q) = q := by
  rintro ⟨t, ht⟩
  let σ : alternatingGroup (Fin 4) :=
    ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
  have h2 : t σ ^ 2 = 1 := by
    rw [← map_pow, show σ ^ 2 = 1 by decide, map_one]
  have only : ∀ g : SL, g ^ 2 = 1 → g = 1 ∨ g = -1 := by decide +kernel
  have triv : ∀ g : SL, g = 1 ∨ g = -1 → pi6 g = 1 := by decide +kernel
  have := triv _ (only _ h2)
  rw [ht] at this
  exact absurd this (by decide)

theorem H3_cube : ∀ g : Heis 3, g ^ 3 = 1 := by
  intro g
  obtain ⟨a, b, c, rfl⟩ := M_surj 3 g
  rw [pow_succ, pow_two, M_mul, M_mul, ← M_one]
  have h : ∀ a b c : ZMod 3, a + a + a = 0 ∧ b + b + b = 0 ∧
      c + c + a * b + c + (a + a) * b = 0 := by decide
  obtain ⟨h1, h2, h3⟩ := h a b c
  rw [h1, h2, h3]

def i3 : C 3 →* Heis 3 := MonoidHom.mk' (fun a => M 3 0 0 a.toAdd) (fun x y => by
  rw [M_mul, toAdd_mul]; simp)

theorem E3 : IsCentralExt i3 (proj 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have range : i3.range = Subgroup.center (Heis 3) := by
    ext g
    rw [(ex03 3).1]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.toAdd, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨ofAdd c, rfl⟩
  refine ⟨fun a b h => ?_, proj_surj 3, by rw [proj_ker, range], range.le⟩
  exact toAdd.injective (M_inj 3 h).2.2

/-- x.grp.extensions.central-extensions.06.solution -/
theorem ex06 :
    (IsCentralExt i2 pi6 ∧ ¬ ∃ t : alternatingGroup (Fin 4) →* SL, ∀ q, pi6 (t q) = q) ∧
    (∀ (G : Type*) [Group G] (ι : C 5 →* G) (π : G →* C 6), IsCentralExt ι π →
      ∃ e : C 5 × C 6 ≃* G, (∀ a, e (a, 1) = ι a) ∧ (∀ p, π (e p) = p.2) ∧
        (∃ t : C 6 →* G, ∀ q, π (t q) = q) ∧ Nonempty (G ≃* C 30)) ∧
    (IsCentralExt i3 (proj 3) ∧ (¬ ∃ t : Multiplicative (ZMod 3 × ZMod 3) →* Heis 3, ∀ q, proj 3 (t q) = q) ∧
      (¬ ∀ x y : Heis 3, x * y = y * x) ∧ Monoid.exponent (Heis 3) = 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have nab := (ex03 3).2.2.2.2.2
  refine ⟨⟨E6, E6_nonsplit⟩, ?_, E3, ?_, nab, ?_⟩
  · intro G _ ι π h
    obtain ⟨u, hu, a, ha⟩ := lift_exists h
    obtain ⟨hv, hp⟩ := correct h hu ha a⁻¹
    have h1 : ∀ a : C 5, a * a⁻¹ ^ 6 = 1 := by decide
    rw [h1 a, map_one] at hp
    obtain ⟨e, he1, he2, hs⟩ := split_of_pow h hv hp
    exact ⟨e, he1, he2, hs, ⟨e.symm.trans (crt (by norm_num : 5 * 6 = 30) (by norm_num)).symm⟩⟩
  · rintro ⟨t, ht⟩
    have key : ∀ x : ZMod 3 × ZMod 3, ∀ g : Heis 3, proj 3 g = ofAdd x → ∃ c, g = M 3 x.1 x.2 c := by
      intro x g hg
      obtain ⟨a, b, c, rfl⟩ := M_surj 3 g
      rw [proj_M] at hg
      have := ofAdd.injective hg
      exact ⟨c, by rw [← this]⟩
    obtain ⟨c, hc⟩ := key (1, 0) _ (ht (ofAdd (1, 0)))
    obtain ⟨d, hd⟩ := key (0, 1) _ (ht (ofAdd (0, 1)))
    have hcomm : ⁅t (ofAdd (1, 0)), t (ofAdd (0, 1))⁆ = 1 := by
      rw [commutatorElement_eq_one_iff_mul_comm, ← map_mul t, ← map_mul t,
        mul_comm (ofAdd ((1 : ZMod 3), (0 : ZMod 3)))]
    rw [hc, hd, M_comm, ← M_one] at hcomm
    exact absurd (M_inj 3 hcomm).2.2 (by simp)
  · have hd : Monoid.exponent (Heis 3) ∣ 3 := Monoid.exponent_dvd_of_forall_pow_eq_one H3_cube
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h | h
    · rw [Monoid.exp_eq_one_iff] at h
      exact absurd (fun x y : Heis 3 => Subsingleton.elim _ _) nab
    · exact h

/-! ### Exercise 7 -/

abbrev G7 := QuaternionGroup 3

def rho : Perm (Fin 3) := finRotate 3
def tau : Perm (Fin 3) := swap 0 1

def pi7 : G7 →* Perm (Fin 3) :=
  MonoidHom.mk' (fun g => match g with
    | .a k => rho ^ (show ZMod 6 from k).val
    | .xa k => tau * rho ^ (show ZMod 6 from k).val)
    (by decide +kernel)

def a7 : G7 := .a 2
def x7 : G7 := .xa 0

def i7 : C 2 →* G7 := MonoidHom.mk' (fun c => if c = 1 then 1 else x7 ^ 2) (by decide +kernel)

/-- x.grp.extensions.central-extensions.07.solution -/
theorem ex07 :
    a7 ^ 3 = 1 ∧ x7 ^ 4 = 1 ∧ x7 * a7 * x7⁻¹ = a7⁻¹ ∧
    (∀ g : G7, ∃ i : Fin 3, ∃ j : Fin 4, g = a7 ^ i.val * x7 ^ j.val) ∧
    Nat.card G7 = 12 ∧ IsCentralExt i7 pi7 ∧ i7.range = Subgroup.zpowers (x7 ^ 2) ∧
    (∀ g : G7, g ^ 2 = 1 → g = 1 ∨ g = x7 ^ 2) ∧
    ¬ ∃ t : Perm (Fin 3) →* G7, ∀ q, pi7 (t q) = q := by
  have only : ∀ g : G7, g ^ 2 = 1 → g = 1 ∨ g = x7 ^ 2 := by decide +kernel
  have E : IsCentralExt i7 pi7 := by
    have h1 : ∀ a b, i7 a = i7 b → a = b := by decide +kernel
    have h2 : ∀ q, ∃ g, pi7 g = q := by decide +kernel
    have h3 : ∀ g, pi7 g = 1 ↔ ∃ a, i7 a = g := by decide +kernel
    have h4 : ∀ a g, g * i7 a = i7 a * g := by decide +kernel
    refine ⟨h1, h2, by ext g; exact h3 g, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mpr (h4 a)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, E, ?_,
    only, ?_⟩
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change (if c = 1 then 1 else x7 ^ 2) ∈ _
      split
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    · rw [Subgroup.zpowers_le]
      exact ⟨ofAdd 1, by decide +kernel⟩
  · rintro ⟨t, ht⟩
    have h2 : t tau ^ 2 = 1 := by
      rw [← map_pow, show tau ^ 2 = 1 by decide, map_one]
    have triv : ∀ g : G7, g = 1 ∨ g = x7 ^ 2 → pi7 g = 1 := by decide +kernel
    have := triv _ (only _ h2)
    rw [ht] at this
    exact absurd this (by decide)

/-! ### Exercise 8 -/

abbrev K4 := C 2 × C 2

def bit : Perm (Fin 3) →* C 2 :=
  MonoidHom.mk' (fun σ => if Perm.sign σ = 1 then 1 else ofAdd 1) (by decide)

/-- x.grp.extensions.central-extensions.08.solution -/
theorem ex08 :
    (∀ (G : Type*) [Group G] (π : G →* K4), Function.Surjective π →
      π.ker ≤ Subgroup.center G → ∀ g h : G, Subgroup.closure {π g, π h} = ⊤ →
      g ^ 2 = 1 → h ^ 2 = 1 → (g * h) ^ 2 = 1 → ∀ x y : G, x * y = y * x) ∧
    (∃ π : Perm (Fin 3) × C 2 →* K4, Function.Surjective π ∧
      π.ker = (alternatingGroup (Fin 3)).prod ⊥ ∧ (∀ x ∈ π.ker, ∀ y ∈ π.ker, x * y = y * x) ∧
      ¬ π.ker ≤ Subgroup.center (Perm (Fin 3) × C 2) ∧
      ∃ g h : Perm (Fin 3) × C 2, g = (swap 0 1, 1) ∧ h = (1, ofAdd 1) ∧
        Subgroup.closure {π g, π h} = ⊤ ∧ g ^ 2 = 1 ∧ h ^ 2 = 1 ∧ (g * h) ^ 2 = 1 ∧
        ¬ ∀ x y : Perm (Fin 3) × C 2, x * y = y * x) := by
  refine ⟨?_, ?_⟩
  · intro G _ π _ hc g h hgen hg hh hgh x y
    have inv : ∀ z : G, z ^ 2 = 1 → z⁻¹ = z := fun z hz =>
      inv_eq_of_mul_eq_one_right (by rw [← pow_two, hz])
    have gh : g * h = h * g := by
      have := inv _ hgh
      rw [mul_inv_rev, inv g hg, inv h hh] at this
      exact this.symm
    let K := Subgroup.closure ({g, h} : Set G)
    have hK : IsMulCommutative K := Subgroup.isMulCommutative_closure (by
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · exact absurd rfl hab
      · exact gh
      · exact gh.symm
      · exact absurd rfl hab)
    have dec : ∀ x : G, ∃ z ∈ Subgroup.center G, ∃ k ∈ K, x = z * k := by
      intro x
      have : π x ∈ K.map π := by
        rw [MonoidHom.map_closure, Set.image_pair, hgen]
        trivial
      obtain ⟨k, hk, e⟩ := this
      refine ⟨x * k⁻¹, hc ?_, k, hk, (inv_mul_cancel_right x k).symm⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
    obtain ⟨z, hz, k, hk, rfl⟩ := dec x
    obtain ⟨w, hw, l, hl, rfl⟩ := dec y
    have kl : Commute k l := by
      have := hK.is_comm.comm ⟨k, hk⟩ ⟨l, hl⟩
      exact congrArg Subtype.val this
    have zc : ∀ a, Commute z a := fun a => (Subgroup.mem_center_iff.mp hz a).symm
    have wc : ∀ a, Commute a w := fun a => Subgroup.mem_center_iff.mp hw a
    exact (((zc w).mul_right (zc l)).mul_left ((wc k).mul_right kl)).eq
  · let π : Perm (Fin 3) × C 2 →* K4 := bit.prodMap (MonoidHom.id _)
    have surj : ∀ q, ∃ g, π g = q := by decide
    have ker : ∀ g, π g = 1 ↔ g.1 ∈ alternatingGroup (Fin 3) ∧ g.2 = 1 := by
      simp only [Perm.mem_alternatingGroup]; decide
    have kerc : ∀ x y, π x = 1 → π y = 1 → x * y = y * x := by decide
    have gen : ∀ q : K4, ∃ i j : Fin 2,
        q = π (swap 0 1, 1) ^ i.val * π (1, ofAdd 1) ^ j.val := by decide
    refine ⟨π, surj, ?_, fun x hx y hy => kerc x y hx hy, ?_,
      _, _, rfl, rfl, ?_, by decide, by decide, by decide, ?_⟩
    · ext g
      rw [MonoidHom.mem_ker, ker, Subgroup.mem_prod, Subgroup.mem_bot]
    · intro h
      have m : ((finRotate 3, 1) : Perm (Fin 3) × C 2) ∈ π.ker := by
        rw [MonoidHom.mem_ker]; decide
      have := Subgroup.mem_center_iff.mp (h m) (swap 0 1, 1)
      exact absurd this (by decide)
    · rw [eq_top_iff]
      intro q _
      obtain ⟨i, j, e⟩ := gen q
      rw [e]
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
    · intro h
      exact absurd (h (swap 0 1, 1) (finRotate 3, 1)) (by decide)

/-! ### Exercise 9 -/

set_option maxRecDepth 20000 in
/-- x.grp.extensions.central-extensions.09.solution -/
theorem ex09 :
    (∀ (A G Q : Type*) [CommGroup A] [Group G] [CommGroup Q] (ι : A →* G) (π : G →* Q),
      IsCentralExt ι π → ∀ c : Q → Q → A, (∀ g h : G, ι (c (π g) (π h)) = ⁅g, h⁆) →
      (∀ x x' y : Q, ∃ g g' h : G, π g = x ∧ π g' = x' ∧ π h = y) ∧
      (∀ g g' h : G, π (g * g') = π g * π g' ∧ ι (c (π g * π g') (π h)) = ⁅g * g', h⁆) ∧
      (∀ g g' h : G, ⁅g * g', h⁆ = (g * ⁅g', h⁆ * g⁻¹) * ⁅g, h⁆) ∧
      (∀ g g' h : G, g * ⁅g', h⁆ * g⁻¹ = ⁅g', h⁆) ∧
      (∀ x x' y : Q, c (x * x') y = c x y * c x' y) ∧
      ((∀ a b : G, a * b = b * a) → ∀ x y : Q, c x y = 1)) ∧
    (∀ σ : Perm (Fin 5), σ 0 < σ 1 → σ 1 < σ 2 → σ 2 < σ 3 → σ 3 < σ 4 → σ = 1) ∧
    (∃ π : QuaternionGroup 2 →* Multiplicative V, Function.Surjective π ∧
      π.ker ≤ Subgroup.center (QuaternionGroup 2) ∧ π qi * π qj = π qj * π qi ∧
      ⁅qi, qj⁆ ≠ 1 ∧ qi * qj ≠ qj * qi ∧ qi * qj = qi ^ 2 * (qj * qi)) := by
  refine ⟨?_, by decide, ⟨f8, f8_ident.1, f8_ident.2.le, mul_comm _ _, by decide +kernel,
    by decide +kernel, by decide +kernel⟩⟩
  intro A G Q _ _ _ ι π h c hc
  have central : ∀ g g' h' : G, g * ⁅g', h'⁆ * g⁻¹ = ⁅g', h'⁆ := by
    intro g g' h'
    rw [← hc, (h.comm _ g).eq, mul_inv_cancel_right]
  have expand : ∀ g g' h' : G, ⁅g * g', h'⁆ = (g * ⁅g', h'⁆ * g⁻¹) * ⁅g, h'⁆ := by
    intro g g' h'
    simp only [commutatorElement_def]
    group
  refine ⟨fun x x' y => ?_, fun g g' h' => ⟨map_mul _ _ _, by rw [← map_mul, hc]⟩, expand,
    central, fun x x' y => ?_, fun ab x y => ?_⟩
  · obtain ⟨g, hg⟩ := h.surj x
    obtain ⟨g', hg'⟩ := h.surj x'
    obtain ⟨k, hk⟩ := h.surj y
    exact ⟨g, g', k, hg, hg', hk⟩
  · obtain ⟨g, rfl⟩ := h.surj x
    obtain ⟨g', rfl⟩ := h.surj x'
    obtain ⟨k, rfl⟩ := h.surj y
    apply h.inj
    rw [← map_mul π, hc, expand, central, map_mul, hc, hc]
    have : Commute ⁅g', k⁆ ⁅g, k⁆ := by
      rw [← hc g k]; exact h.comm _ _
    exact this.eq
  · obtain ⟨g, rfl⟩ := h.surj x
    obtain ⟨k, rfl⟩ := h.surj y
    apply h.inj
    rw [hc, map_one, commutatorElement_eq_one_iff_mul_comm, ab]

end Arche.Lessons.Sol.L5.B4
