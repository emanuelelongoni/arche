import Arche.Lessons.ExactSequences.Snake

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/sequences.yaml` assert. -/

namespace Arche.Drills.Claims.Sequences

open Function

/-! ### What fits between? -/

section Between

/-- `B` stands in a short exact sequence `0 → ℤ/m → B → ℤ/n → 0`. -/
def Fits (m n : ℕ) (B : Type*) [AddCommGroup B] : Prop :=
  ∃ (f : ZMod m →+ B) (g : B →+ ZMod n), Injective f ∧ Exact f g ∧ Surjective g

lemma Fits.congr {m n : ℕ} {B B' : Type*} [AddCommGroup B] [AddCommGroup B'] (e : B ≃+ B')
    (h : Fits m n B) : Fits m n B' := by
  obtain ⟨f, g, hf, ex, hg⟩ := h
  refine ⟨e.toAddMonoidHom.comp f, g.comp e.symm.toAddMonoidHom, e.injective.comp hf, fun y => ?_,
    hg.comp e.symm.surjective⟩
  change g (e.symm y) = 0 ↔ ∃ x, e (f x) = y
  rw [ex (e.symm y)]
  exact exists_congr fun x => e.eq_symm_apply

/-- Assignment `what-fits-between`, note: for each common divisor `d` of `m` and `n` the group
`ℤ/d ⊕ ℤ/(mn/d)` stands in such a sequence. -/
theorem fits_of_dvd (m n d : ℕ) (hm : 0 < m) (hn : 0 < n) (hdm : d ∣ m) (hdn : d ∣ n) :
    Fits m n (ZMod d × ZMod (m * n / d)) := by
  obtain ⟨a, rfl⟩ := hdm
  obtain ⟨b, rfl⟩ := hdn
  have hd : 0 < d := Nat.pos_of_mul_pos_right hm
  have hN : d * a * (d * b) / d = d * a * b := by
    rw [show d * a * (d * b) = d * (d * a * b) by ring, Nat.mul_div_cancel_left _ hd]
  rw [hN]
  -- `1` goes to `(1, b)`, and `(x, y)` goes to `y - bx`.
  let f0 : ℤ →+ ZMod d × ZMod (d * a * b) := (zmultiplesHom _) (1, (b : ZMod (d * a * b)))
  have f0v : ∀ z : ℤ, f0 z = ((z : ZMod d), ((z * b : ℤ) : ZMod (d * a * b))) := by
    intro z; simp [f0]
  let f : ZMod (d * a) →+ ZMod d × ZMod (d * a * b) := ZMod.lift (d * a) ⟨f0, by
    rw [f0v]
    ext
    · simp
    · change (((((d * a : ℕ) : ℤ) * b : ℤ)) : ZMod (d * a * b)) = 0
      exact_mod_cast ZMod.natCast_self (d * a * b)⟩
  have fv : ∀ z : ℤ, f (z : ZMod (d * a)) = ((z : ZMod d), ((z * b : ℤ) : ZMod (d * a * b))) := by
    intro z; rw [← f0v]; exact ZMod.lift_coe _ _ _
  let p : ZMod d →+ ZMod (d * b) := ZMod.lift d ⟨(zmultiplesHom _) (b : ZMod (d * b)), by
    have := ZMod.natCast_self (d * b)
    push_cast at this
    simpa using this⟩
  have pv : ∀ z : ℤ, p (z : ZMod d) = ((z * b : ℤ) : ZMod (d * b)) := by
    intro z; simp [p]
  have hq : d * b ∣ d * a * b := ⟨a, by ring⟩
  let q : ZMod (d * a * b) →+ ZMod (d * b) := (ZMod.castHom hq _).toAddMonoidHom
  have qv : ∀ z : ℤ, q (z : ZMod (d * a * b)) = (z : ZMod (d * b)) := fun z => map_intCast
    (ZMod.castHom hq _) z
  let g : ZMod d × ZMod (d * a * b) →+ ZMod (d * b) :=
    q.comp (AddMonoidHom.snd _ _) - p.comp (AddMonoidHom.fst _ _)
  have gv : ∀ x y : ℤ, g ((x : ZMod d), (y : ZMod (d * a * b))) =
      ((y - x * b : ℤ) : ZMod (d * b)) := by
    intro x y
    change q (y : ZMod (d * a * b)) - p (x : ZMod d) = _
    rw [qv, pv]; push_cast; ring
  refine ⟨f, g, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [fv] at hx
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrArg Prod.snd hx)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hb : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hn).ne'
    push_cast at h2 ⊢
    exact Int.dvd_of_mul_dvd_mul_right hb h2
  · rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    rw [gv]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
      refine ⟨((x + d * t : ℤ) : ZMod (d * a)), ?_⟩
      rw [fv]
      ext
      · simp
      · change ((_ : ℤ) : ZMod (d * a * b)) = ((_ : ℤ) : ZMod (d * a * b))
        congr 1
        push_cast at ht
        linear_combination -ht
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective w
      rw [← gv, ← hw, fv, gv]
      simp
  · intro y
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨(((0 : ℤ) : ZMod d), (y : ZMod (d * a * b))), by rw [gv]; simp⟩

variable {B : Type*} [AddCommGroup B]

/-- Assignment `what-fits-between`, part 2: if `b` lies over `1`, then `n b` comes from an element
of `ℤ/m`. -/
theorem carry_exists {m n : ℕ} (f : ZMod m →+ B) (g : B →+ ZMod n) (ex : Exact f g) (b : B)
    (hb : g b = 1) : ∃ k : ℤ, (n : ℤ) • b = f (k : ZMod m) := by
  obtain ⟨x, hx⟩ := (ex ((n : ℤ) • b)).1 (by simp [hb])
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨k, hx.symm⟩

lemma card_middle {m n : ℕ} (f : ZMod m →+ B) (g : B →+ ZMod n) (hf : Injective f)
    (ex : Exact f g) (hg : Surjective g) : Nat.card B = m * n := by
  have h1 : g.ker = f.range := by
    ext x; exact ex x
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv, h1,
    ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, Nat.card_zmod, Nat.card_zmod, mul_comm]

/-- A unit `u` of `ℤ/m` and a number `j` with `u d = k + n j` in `ℤ/m`. -/
lemma change_basis (m n : ℕ) (hm : 0 < m) (k : ℤ) :
    ∃ (u : (ZMod m)ˣ) (j : ℤ),
      (u : ZMod m) * ((Nat.gcd (Nat.gcd m n) k.natAbs : ℕ) : ZMod m) = k + n * j := by
  have : NeZero m := ⟨hm.ne'⟩
  set e := Nat.gcd m n with he
  obtain ⟨d, hd, u0, hu, hk⟩ := ZMod.eq_unit_mul_divisor (k : ZMod e)
  obtain ⟨u, hu'⟩ := ZMod.unitsMap_surjective (Nat.gcd_dvd_left m n) hu.unit
  have hu2 : ((u : ZMod m).cast : ZMod e) = u0 := by
    have := congrArg Units.val hu'
    simpa [ZMod.unitsMap_def] using this
  obtain ⟨w, hw⟩ := ZMod.intCast_surjective (u : ZMod m)
  have hu3 : (w : ZMod e) = u0 := by
    rw [← hu2, ← hw]
    exact (map_intCast (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod e)) w).symm
  have hdiv : (e : ℤ) ∣ w * d - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hk, hu3, sub_self]
  have hgcd : Nat.gcd e k.natAbs = d := by
    apply Nat.dvd_antisymm
    · obtain ⟨v, hv⟩ := hu.exists_left_inv
      obtain ⟨v, rfl⟩ := ZMod.intCast_surjective v
      have h1 : (e : ℤ) ∣ v * k - d := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hk, ← mul_assoc, hv, one_mul, sub_self]
      have h2 : ((Nat.gcd e k.natAbs : ℕ) : ℤ) ∣ e := by exact_mod_cast Nat.gcd_dvd_left _ _
      have h3 : ((Nat.gcd e k.natAbs : ℕ) : ℤ) ∣ k := by
        rw [Int.natCast_dvd]; exact Nat.gcd_dvd_right _ _
      have h4 := (dvd_sub_right (h3.mul_left v)).1 (h2.trans h1)
      exact_mod_cast h4
    · apply Nat.dvd_gcd hd
      rw [← Int.natCast_dvd]
      have h2 : (d : ℤ) ∣ e := by exact_mod_cast hd
      exact (dvd_sub_right (Dvd.intro_left w rfl)).1 (h2.trans hdiv)
  rw [hgcd]
  obtain ⟨t, ht⟩ := hdiv
  have bz := Nat.gcd_eq_gcd_ab m n
  rw [← he] at bz
  refine ⟨u, Nat.gcdB m n * t, ?_⟩
  rw [← hw]
  have : (w * d : ℤ) = k + n * (Nat.gcdB m n * t) + m * (Nat.gcdA m n * t) := by
    linear_combination ht + t * bz
  have h2 := congrArg (Int.cast : ℤ → ZMod m) this
  push_cast at h2 ⊢
  simpa using h2

/-- Assignment `what-fits-between`, part 2 and note: `m`, `n` and `k` tell what `B` is. If `b` lies
over `1` and `n b` is the image of `k`, then `B` is isomorphic to `ℤ/d ⊕ ℤ/(mn/d)`, where `d` is the
greatest common divisor of `m`, `n` and `k`. -/
theorem known_by_carry {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : ZMod m →+ B) (g : B →+ ZMod n)
    (hf : Injective f) (ex : Exact f g) (hg : Surjective g) (b : B) (hb : g b = 1) (k : ℤ)
    (hk : (n : ℤ) • b = f (k : ZMod m)) (d : ℕ) (hd : d = Nat.gcd (Nat.gcd m n) k.natAbs) :
    Nonempty (B ≃+ ZMod d × ZMod (m * n / d)) := by
  obtain ⟨u, j, huj⟩ := change_basis m n hm k
  rw [← hd] at huj
  have hde : d ∣ Nat.gcd m n := hd ▸ Nat.gcd_dvd_left _ _
  have cardB := card_middle f g hf ex hg
  obtain ⟨a, ha⟩ := hde.trans (Nat.gcd_dvd_left m n)
  obtain ⟨c, hc⟩ := hde.trans (Nat.gcd_dvd_right m n)
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right (ha ▸ hm)
  have hN : m * n / d = a * n := by
    rw [ha, mul_assoc, Nat.mul_div_cancel_left _ hd0]
  rw [hN]
  -- the new element over `1`, and the element of order `d`
  let b' := b + f (j : ZMod m)
  have nb : (n : ℤ) • b' = (d : ℤ) • f u := by
    rw [smul_add, hk, ← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_natCast]
    rw [← huj, mul_comm]
  let e := f u - (c : ℤ) • b'
  have he : (d : ℤ) • e = 0 := by
    rw [smul_sub, smul_smul, ← nb, hc]; push_cast; exact sub_self _
  have hb' : ((a * n : ℕ) : ℤ) • b' = 0 := by
    push_cast
    rw [mul_smul, nb, smul_smul, ← map_zsmul]
    have : ((a : ℤ) * d) • (u : ZMod m) = 0 := by
      rw [zsmul_eq_mul]
      have h := ZMod.natCast_self m
      have h2 : (((a : ℤ) * d : ℤ) : ZMod m) = 0 := by
        have h3 : (a : ℤ) * d = (m : ℕ) := by rw [ha]; push_cast; ring
        rw [h3]; exact_mod_cast h
      rw [h2, zero_mul]
    rw [this, map_zero]
  let h1 : ZMod d →+ B := ZMod.lift d ⟨(zmultiplesHom _) e, by simpa using he⟩
  let h2 : ZMod (a * n) →+ B := ZMod.lift (a * n) ⟨(zmultiplesHom _) b', by simpa using hb'⟩
  have v1 : ∀ z : ℤ, h1 z = z • e := fun z => by simp [h1]
  have v2 : ∀ z : ℤ, h2 z = z • b' := fun z => by simp [h2]
  let h : ZMod d × ZMod (a * n) →+ B := h1.coprod h2
  have hv : ∀ x y : ℤ, h ((x : ZMod d), (y : ZMod (a * n))) = x • e + y • b' := fun x y => by
    simp [h, v1, v2]
  have sur : Surjective h := by
    intro z
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective (g z)
    have g0 : g (z - y • b') = 0 := by
      have : g (f (j : ZMod m)) = 0 := ex.apply_apply_eq_zero _
      simp [b', hb, this, hy]
    obtain ⟨x, hx⟩ := (ex _).1 g0
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (x * ((u⁻¹ : (ZMod m)ˣ) : ZMod m))
    have hx' : x = t • (u : ZMod m) := by
      rw [zsmul_eq_mul, ht, mul_assoc, Units.inv_mul, mul_one]
    refine ⟨((t : ZMod d), ((t * c + y : ℤ) : ZMod (a * n))), ?_⟩
    rw [hv, add_smul, mul_smul]
    have : z = t • f u + y • b' := by rw [← map_zsmul, ← hx', hx, sub_add_cancel]
    rw [this]
    simp only [e, smul_sub]
    abel
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [cardB]; positivity)
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hm)
  have : NeZero d := ⟨hd0.ne'⟩
  have : NeZero (a * n) := ⟨by positivity⟩
  have bij : Bijective h := (Nat.bijective_iff_surjective_and_card h).2 ⟨sur, by
    rw [cardB, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ha, mul_assoc]⟩
  exact ⟨(AddEquiv.ofBijective h bij).symm⟩

/-- Assignment `what-fits-between`, note: the groups that fit are exactly the groups
`ℤ/d ⊕ ℤ/(mn/d)` for the common divisors `d` of `m` and `n`. -/
theorem fits_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Fits m n B ↔ ∃ d, d ∣ m ∧ d ∣ n ∧ Nonempty (B ≃+ ZMod d × ZMod (m * n / d)) := by
  constructor
  · rintro ⟨f, g, hf, ex, hg⟩
    obtain ⟨b, hb⟩ := hg 1
    obtain ⟨k, hk⟩ := carry_exists f g ex b hb
    have hd := Nat.gcd_dvd_left (Nat.gcd m n) k.natAbs
    exact ⟨_, hd.trans (Nat.gcd_dvd_left _ _), hd.trans (Nat.gcd_dvd_right _ _),
      known_by_carry hm hn f g hf ex hg b hb k hk _ rfl⟩
  · rintro ⟨d, h1, h2, ⟨e⟩⟩
    exact (fits_of_dvd m n d hm hn h1 h2).congr e.symm

/-- Assignment `what-fits-between`, note: there is one for each common divisor, so different common
divisors give groups that are not isomorphic. -/
theorem divisor_unique {m n d d' : ℕ} (hm : 0 < m) (hn : 0 < n) (h1 : d ∣ m) (h2 : d ∣ n)
    (h1' : d' ∣ m) (h2' : d' ∣ n)
    (e : ZMod d × ZMod (m * n / d) ≃+ ZMod d' × ZMod (m * n / d')) : d = d' := by
  have ex : ∀ d, d ∣ m → d ∣ n →
      AddMonoid.exponent (ZMod d × ZMod (m * n / d)) = m * n / d := by
    intro d h1 h2
    rw [AddMonoid.exponent_prod, ZMod.exponent, ZMod.exponent]
    exact Nat.lcm_eq_right (Nat.dvd_div_of_mul_dvd (mul_dvd_mul h1 h2))
  have h := AddMonoid.exponent_eq_of_addEquiv e
  rw [ex d h1 h2, ex d' h1' h2'] at h
  have p : 0 < m * n := Nat.mul_pos hm hn
  have a := Nat.div_mul_cancel (h1.mul_right n)
  have a' := Nat.div_mul_cancel (h1'.mul_right n)
  rw [h] at a
  exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd p (h1'.mul_right n))
    (Nat.pos_of_dvd_of_pos h1' hm)) (a.trans a'.symm)

/-- Assignment `what-fits-between`, note: for `m = n = 4` there are three groups. -/
theorem four_four : (Fits 4 4 B ↔ Nonempty (B ≃+ ZMod 16) ∨ Nonempty (B ≃+ ZMod 2 × ZMod 8) ∨
      Nonempty (B ≃+ ZMod 4 × ZMod 4)) ∧
    IsEmpty (ZMod 16 ≃+ ZMod 2 × ZMod 8) ∧ IsEmpty (ZMod 16 ≃+ ZMod 4 × ZMod 4) ∧
    IsEmpty (ZMod 2 × ZMod 8 ≃+ ZMod 4 × ZMod 4) := by
  have o : ZMod 1 × ZMod 16 ≃+ ZMod 16 := AddEquiv.uniqueProd
  refine ⟨?_, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · rw [fits_iff (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨d, h, -, ⟨e⟩⟩
      have : d ≤ 4 := Nat.le_of_dvd (by norm_num) h
      interval_cases d
      · omega
      · exact Or.inl ⟨e.trans o⟩
      · exact Or.inr (Or.inl ⟨e⟩)
      · omega
      · exact Or.inr (Or.inr ⟨e⟩)
    · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
      · exact ⟨1, by norm_num, by norm_num, ⟨e.trans o.symm⟩⟩
      · exact ⟨2, by norm_num, by norm_num, ⟨e⟩⟩
      · exact ⟨4, by norm_num, by norm_num, ⟨e⟩⟩
  · have := divisor_unique (m := 4) (n := 4) (d := 1) (d' := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (o.trans e)
    omega
  · have := divisor_unique (m := 4) (n := 4) (d := 1) (d' := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (o.trans e)
    omega
  · have := divisor_unique (m := 4) (n := 4) (d := 2) (d' := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) e
    omega

end Between

/-! ### From one row to the next -/

section Rows

/-- `ℤ/2 → ℤ/4`, `1 ↦ 2`. -/
def two : ZMod 2 →ₗ[ℤ] ZMod 4 :=
  (ZMod.lift 2 ⟨(zmultiplesHom _) (2 : ZMod 4), by decide⟩).toIntLinearMap

/-- `ℤ/4 → ℤ/2`, `1 ↦ 1`. -/
def onto : ZMod 4 →ₗ[ℤ] ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) _).toAddMonoidHom.toIntLinearMap

/-- Multiplication by 2. -/
def dbl (n : ℕ) : ZMod n →ₗ[ℤ] ZMod n := LinearMap.lsmul ℤ (ZMod n) 2

/-- Assignment `from-one-row-to-the-next`, note (the snake lemma): if both rows are short exact and
both squares commute, the sequence
`0 → ker α → ker β → ker γ → coker α → coker β → coker γ → 0` is exact, where the outer maps are
induced by `f`, `g`, `f'`, `g'`, and the middle map `δ` takes `c` to the class of any `x` with
`f' x = β y` and `g y = c`. This is `Arche.Lessons.ExactSequences.Snake.canonical`. -/
theorem snake {R : Type*} [Ring R] {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (α : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
    (hf : Injective f) (ex : Exact f g) (hg : Surjective g)
    (hf' : Injective f') (ex' : Exact f' g') (hg' : Surjective g')
    (left : ∀ x, β (f x) = f' (α x)) (right : ∀ y, γ (g y) = g' (β y)) :
    ∃ (s : α.ker →ₗ[R] β.ker) (t : β.ker →ₗ[R] γ.ker) (δ : γ.ker →ₗ[R] (A' ⧸ α.range))
      (w : (A' ⧸ α.range) →ₗ[R] (B' ⧸ β.range)) (z : (B' ⧸ β.range) →ₗ[R] (C' ⧸ γ.range)),
      (∀ x, (s x).val = f x.val) ∧ (∀ y, (t y).val = g y.val) ∧
      (∀ x, w (α.range.mkQ x) = β.range.mkQ (f' x)) ∧
      (∀ y, z (β.range.mkQ y) = γ.range.mkQ (g' y)) ∧
      (∀ c y x, g y = c.val → f' x = β y → δ c = α.range.mkQ x) ∧
      Injective s ∧ Exact s t ∧ Exact t δ ∧ Exact δ w ∧ Exact w z ∧ Surjective z := by
  obtain ⟨s, t, w, z, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    Arche.Lessons.ExactSequences.Snake.canonical f g f' g' α β γ ex hg hf' ex' left right
  exact ⟨s, t, δ, w, z, h1, h2, h3, h4, h5, h10 hf, h6, h7, h8, h9, h11 hg'⟩

/-- Assignment `from-one-row-to-the-next`, part 1: the rows are short exact, and both squares
commute. -/
theorem rows : Injective two ∧ Exact two onto ∧ Surjective onto ∧
    (∀ x, dbl 4 (two x) = two (dbl 2 x)) ∧ ∀ y, dbl 2 (onto y) = onto (dbl 4 y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · change ∀ y, onto y = 0 ↔ ∃ x, two x = y
    decide
  · decide
  · decide
  · decide

/-- Assignment `from-one-row-to-the-next`, note: all six modules have two elements. -/
theorem six_modules :
    Nat.card (dbl 2).ker = 2 ∧ Nat.card (dbl 4).ker = 2 ∧
    Nat.card (ZMod 2 ⧸ (dbl 2).range) = 2 ∧ Nat.card (ZMod 4 ⧸ (dbl 4).range) = 2 := by
  have k2 : Nat.card (dbl 2).ker = 2 := by
    have e : {x : ZMod 2 // dbl 2 x = 0} ≃ (dbl 2).ker := Equiv.refl _
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have k4 : Nat.card (dbl 4).ker = 2 := by
    have e : {x : ZMod 4 // dbl 4 x = 0} ≃ (dbl 4).ker := Equiv.refl _
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  -- the cokernel is as large as the kernel
  have c : ∀ n : ℕ, 0 < n → Nat.card (ZMod n ⧸ (dbl n).range) = Nat.card (dbl n).ker := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    have h1 := Submodule.card_eq_card_quotient_mul_card (dbl n).range
    have h2 := Submodule.card_eq_card_quotient_mul_card (dbl n).ker
    rw [Nat.card_congr (dbl n).quotKerEquivRange.toEquiv] at h2
    have p : 0 < Nat.card (dbl n).range := Nat.card_pos
    rw [h1, mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left p (by linarith)
  exact ⟨k2, k4, (c 2 (by norm_num)).trans k2, (c 4 (by norm_num)).trans k4⟩

/-- Assignment `from-one-row-to-the-next`, note: the map from `ker β` to `ker γ` is `0`. -/
theorem middle_zero (y : ZMod 4) (h : y ∈ (dbl 4).ker) : onto y = 0 := by
  have : ∀ y, dbl 4 y = 0 → onto y = 0 := by decide
  exact this y h

/-- Assignment `from-one-row-to-the-next`, note: the new map sends `1` to `1`. For every map `δ` with
the rule of the walk, `1` lies in `ker γ` and goes to the class of `1`, which is not `0`. -/
theorem new_map (δ : (dbl 2).ker →ₗ[ℤ] (ZMod 2 ⧸ (dbl 2).range))
    (h : ∀ c y x, onto y = c.val → two x = dbl 4 y → δ c = (dbl 2).range.mkQ x) :
    ∃ h1 : (1 : ZMod 2) ∈ (dbl 2).ker,
      δ ⟨1, h1⟩ = (dbl 2).range.mkQ 1 ∧ (dbl 2).range.mkQ (1 : ZMod 2) ≠ 0 := by
  refine ⟨(by decide : dbl 2 1 = 0), h _ 1 1 (by decide) (by decide), fun h0 => ?_⟩
  have h1 : (1 : ZMod 2) ∈ (dbl 2).range := (Submodule.Quotient.mk_eq_zero _).1 h0
  have h2 : ¬ ∃ x, dbl 2 x = 1 := by decide
  exact h2 h1

end Rows

/-! ### Squared paper, glued -/

section Paper

/-- The corners of the paper, `(row, column)`, counted from above and from the left. -/
abbrev Corner := Fin 4 × Fin 4
/-- The edges of the paper: `inl (r, c)` goes from the corner `(r, c)` to `(r, c + 1)`, and
`inr (r, c)` goes from `(r, c)` to `(r + 1, c)`. -/
abbrev Edge := (Fin 4 × Fin 3) ⊕ (Fin 3 × Fin 4)
/-- The squares; the square `(r, c)` has `(r, c)` as its first corner. No two are glued. -/
abbrev Square := Fin 3 × Fin 3

/-- What is glued to what. The right side goes to the left side. The lower side goes to the upper
side, in the same order (`t = false`) or in the opposite order (`t = true`). -/
inductive GlueCorner (t : Bool) : Corner → Corner → Prop
  | side (r : Fin 4) : GlueCorner t (r, 3) (r, 0)
  | top (c : Fin 4) : GlueCorner t (3, c) (0, if t then c.rev else c)

/-- The same for the edges. -/
inductive GlueEdge (t : Bool) : Edge → Edge → Prop
  | side (r : Fin 3) : GlueEdge t (.inr (r, 3)) (.inr (r, 0))
  | top (c : Fin 3) : GlueEdge t (.inl (3, c)) (.inl (0, if t then c.rev else c))

/-- The corners after the gluing, each named by a corner of the paper off the lower and right side. -/
abbrev V := Fin 3 × Fin 3
/-- The edges after the gluing. -/
abbrev E := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)

/-- The column that a corner on the left or right side falls on. -/
def col (c : Fin 4) : Fin 3 := if h : (c : ℕ) < 3 then ⟨c, h⟩ else 0

/-- The corner after the gluing. -/
def corner (t : Bool) : Corner → V
  | (r, c) => if h : (r : ℕ) < 3 then (⟨r, h⟩, col c) else (0, col (if t then c.rev else c))

/-- The edge after the gluing, and whether its direction is kept. -/
def edge (t : Bool) : Edge → E × Bool
  | .inl (r, c) => if h : (r : ℕ) < 3 then (.inl (⟨r, h⟩, c), true)
      else (.inl (0, if t then c.rev else c), !t)
  | .inr (r, c) => (.inr (r, col c), true)

/-- The corner of the paper that names a corner after the gluing. -/
def nameV : V → Corner := fun v => (v.1.castSucc, v.2.castSucc)
/-- The edge of the paper that names an edge after the gluing. -/
def nameE : E → Edge
  | .inl v => .inl (v.1.castSucc, v.2)
  | .inr v => .inr (v.1, v.2.castSucc)

lemma quot_equiv {X Y : Type} (r : X → X → Prop) (p : X → Y) (n : Y → X)
    (h1 : ∀ x y, r x y → p x = p y) (h2 : ∀ x, Relation.ReflTransGen r x (n (p x)))
    (h3 : ∀ y, p (n y) = y) : Bijective (Quot.lift p h1) := by
  refine ⟨fun a b h => ?_, fun y => ⟨Quot.mk _ (n y), h3 y⟩⟩
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  have k : ∀ x, Quot.mk r x = Quot.mk r (n (p x)) := fun x =>
    by
    have g : ∀ x y, Relation.ReflTransGen r x y → Quot.mk r x = Quot.mk r y := by
      intro x y h
      induction h with
      | refl => rfl
      | tail _ s ih => exact ih.trans (Quot.sound s)
    exact g _ _ (h2 x)
  rw [k a, k b]
  exact congrArg (fun y => Quot.mk r (n y)) h

/-- `corner` is the gluing of the corners: two corners fall together exactly if they are glued. -/
lemma corner_glues (t : Bool) : ∃ h, Bijective (Quot.lift (r := GlueCorner t) (corner t) h) := by
  refine ⟨?_, quot_equiv _ _ nameV ?_ ?_ (by revert t; decide)⟩
  · rintro _ _ (r | c)
    · revert r t; decide
    · revert c t; decide
  · rintro _ _ (r | c)
    · revert r t; decide
    · revert c t; decide
  · have s := GlueCorner.side (t := t)
    have u := GlueCorner.top (t := t)
    have low : ∀ r : Fin 3, ∀ c, Relation.ReflTransGen (GlueCorner t) (r.castSucc, c)
        (nameV (r, col c)) := by
      intro r c
      fin_cases c
      · exact .refl
      · exact .refl
      · exact .refl
      · exact .single (s _)
    rintro ⟨r, c⟩
    induction r using Fin.lastCases with
    | cast r =>
      have : corner t (r.castSucc, c) = (r, col c) := by simp [corner]
      rw [this]; exact low r c
    | last =>
      have : corner t (Fin.last 3, c) = (0, col (if t then c.rev else c)) := by simp [corner]
      rw [this]; exact .head (u c) (low 0 _)

/-- `edge` is the gluing of the edges. -/
lemma edge_glues (t : Bool) :
    ∃ h, Bijective (Quot.lift (r := GlueEdge t) (fun x => (edge t x).1) h) := by
  refine ⟨?_, quot_equiv _ _ nameE ?_ ?_ (by revert t; decide)⟩
  · rintro _ _ (r | c)
    · revert r t; decide
    · revert c t; decide
  · rintro _ _ (r | c)
    · revert r t; decide
    · revert c t; decide
  · rintro (⟨r, c⟩ | ⟨r, c⟩)
    · induction r using Fin.lastCases with
      | cast r =>
        have : (edge t (.inl (r.castSucc, c))).1 = .inl (r, c) := by simp [edge]
        rw [this]; exact .refl
      | last =>
        have : (edge t (.inl (Fin.last 3, c))).1 = .inl (0, if t then c.rev else c) := by
          simp [edge]
        rw [this]; exact .single (.top c)
    · fin_cases c
      · exact .refl
      · exact .refl
      · exact .refl
      · exact .single (.side r)

/-- Assignment `squared-paper-glued`, note: after the first gluing (`t = false`) there are 9 corners,
18 edges and 9 squares; the same holds after the second (`t = true`). -/
theorem counts (t : Bool) : Nat.card (Quot (GlueCorner t)) = 9 ∧ Nat.card (Quot (GlueEdge t)) = 18 ∧
    Nat.card Square = 9 := by
  obtain ⟨_, h1⟩ := corner_glues t
  obtain ⟨_, h2⟩ := edge_glues t
  rw [Nat.card_congr (Equiv.ofBijective _ h1), Nat.card_congr (Equiv.ofBijective _ h2)]
  simp

variable (F : Type*) [Field F] (t : Bool)

/-- A corner of the paper as an element of `C₀`. -/
def pt (x : Corner) : V → F := Pi.single (corner t x) 1

/-- An edge of the paper as an element of `C₁`: with a minus sign if it was turned round. -/
def ed (x : Edge) : E → F := Pi.single (edge t x).1 (if (edge t x).2 then 1 else -1)

/-- The beginning of an edge of the paper. -/
def start : Edge → Corner
  | .inl (r, c) => (r, c.castSucc)
  | .inr (r, c) => (r.castSucc, c)
/-- The end of an edge of the paper. -/
def stop : Edge → Corner
  | .inl (r, c) => (r, c.succ)
  | .inr (r, c) => (r.succ, c)

/-- An edge goes to its end minus its beginning. -/
def d1 : (E → F) →ₗ[F] (V → F) :=
  Fintype.linearCombination F fun e => pt F t (stop (nameE e)) - pt F t (start (nameE e))

/-- A square goes to the sum of its four edges, with a minus sign where one goes against the
direction of the edge. -/
def d2 : (Square → F) →ₗ[F] (E → F) :=
  Fintype.linearCombination F fun q =>
    ed F t (.inl (q.1.castSucc, q.2)) + ed F t (.inr (q.1, q.2.succ))
      - ed F t (.inl (q.1.succ, q.2)) - ed F t (.inr (q.1, q.2.castSucc))

/-- The rule for `d1` holds for every edge of the paper, also for the glued ones. -/
theorem d1_ed (x : Edge) : d1 F t (ed F t x) = pt F t (stop x) - pt F t (start x) := by
  have key : ∀ t x, (if (edge t x).2 then
      corner t (stop (nameE (edge t x).1)) = corner t (stop x) ∧
        corner t (start (nameE (edge t x).1)) = corner t (start x)
      else corner t (stop (nameE (edge t x).1)) = corner t (start x) ∧
        corner t (start (nameE (edge t x).1)) = corner t (stop x)) := by decide
  have k := key t x
  rw [d1, ed, Fintype.linearCombination_apply_single]
  simp only [pt]
  split_ifs at k ⊢
  · rw [k.1, k.2, one_smul]
  · rw [k.1, k.2, neg_one_smul, neg_sub]

/-- Assignment `squared-paper-glued`, part 1: this is a complex, for both gluings. -/
theorem complex (x : Square → F) : d1 F t (d2 F t x) = 0 := by
  rw [d2, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [map_smul]
  simp only [map_add, map_sub, d1_ed, start, stop]
  rw [show ∀ a b c d : V → F, (b - a) + (d - b) - (d - c) - (c - a) = 0 by intros; abel, smul_zero]

/-- `H₀`: what is left of the corners. -/
abbrev H0 := (V → F) ⧸ (d1 F t).range
/-- `H₁`: what goes to `0`, modulo what comes from the squares. -/
abbrev H1 := (d1 F t).ker ⧸ (d2 F t).range.submoduleOf (d1 F t).ker
/-- `H₂`: what goes to `0` among the squares. -/
abbrev H2 := (d2 F t).ker

lemma name (t : Bool) (v : V) : corner t (nameV v) = v := by revert t v; decide

lemma d1_rank : Module.finrank F (H0 F t) = 1 ∧ Module.finrank F (d1 F t).ker = 10 := by
  have q : ∀ x : Edge, (d1 F t).range.mkQ (pt F t (stop x)) =
      (d1 F t).range.mkQ (pt F t (start x)) := by
    intro x
    rw [← sub_eq_zero, ← map_sub, ← d1_ed]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
  have con : ∀ v : V, (d1 F t).range.mkQ (Pi.single v 1) = (d1 F t).range.mkQ (pt F t (0, 0)) := by
    have row : ∀ r : Fin 4, (d1 F t).range.mkQ (pt F t (r, 0)) =
        (d1 F t).range.mkQ (pt F t (0, 0)) := by
      intro r
      induction r using Fin.induction with
      | zero => rfl
      | succ r ih => exact (q (.inr (r, 0))).trans ih
    have all : ∀ (r c : Fin 4), (d1 F t).range.mkQ (pt F t (r, c)) =
        (d1 F t).range.mkQ (pt F t (0, 0)) := by
      intro r c
      induction c using Fin.induction with
      | zero => exact row r
      | succ c ih => exact (q (.inl (r, c))).trans ih
    intro v
    have h : corner t (nameV v) = v := name t v
    have := all (nameV v).1 (nameV v).2
    rwa [show pt F t ((nameV v).1, (nameV v).2) = Pi.single v 1 by
      rw [pt, Prod.mk.eta, h]] at this
  -- the sum of the coefficients
  let σ : (V → F) →ₗ[F] F := Fintype.linearCombination F fun _ => 1
  have σ1 : ∀ v : V, ∀ a : F, σ (Pi.single v a) = a := fun v a => by
    simp [σ, Fintype.linearCombination_apply_single]
  have hr : (d1 F t).range = σ.ker := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : d1 F t x = ∑ e, x e • (pt F t (stop (nameE e)) - pt F t (start (nameE e))) :=
        Fintype.linearCombination_apply _ _ _
      rw [LinearMap.mem_ker, hx, map_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [map_smul, map_sub, pt, pt, σ1, σ1, sub_self, smul_zero]
    · intro y hy
      rw [← Submodule.ker_mkQ (d1 F t).range]
      change (d1 F t).range.mkQ y = 0
      have e : y = ∑ v, y v • (Pi.single v 1 : V → F) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      have hs : ∑ v, y v = 0 := by
        have : σ y = 0 := hy
        simpa [σ, Fintype.linearCombination_apply] using this
      rw [e, map_sum]
      simp only [map_smul, con]
      rw [← Finset.sum_smul, hs, zero_smul]
  have hσ : Surjective σ := fun a => ⟨Pi.single (0, 0) a, σ1 _ a⟩
  have h0 : Module.finrank F (H0 F t) = 1 := by
    have e := (Submodule.quotEquivOfEq _ _ hr).trans (σ.quotKerEquivOfSurjective hσ)
    rw [e.finrank_eq, Module.finrank_self]
  have a := (d1 F t).range.finrank_quotient_add_finrank
  have b := (d1 F t).finrank_range_add_finrank_ker
  rw [h0] at a
  simp only [Module.finrank_fintype_fun_eq_card] at a b
  norm_num at a b
  exact ⟨h0, by omega⟩

/-- The Euler count: the three dimensions are tied together. -/
lemma h1_rank : Module.finrank F (H1 F t) = 1 + Module.finrank F (H2 F t) := by
  have le : (d2 F t).range ≤ (d1 F t).ker := by
    rintro _ ⟨x, rfl⟩; exact complex F t x
  have a := ((d2 F t).range.submoduleOf (d1 F t).ker).finrank_quotient_add_finrank
  have b := (d2 F t).finrank_range_add_finrank_ker
  rw [(Submodule.submoduleOfEquivOfLe le).finrank_eq, (d1_rank F t).2] at a
  simp only [Module.finrank_fintype_fun_eq_card] at b
  norm_num at b
  change Module.finrank F (H1 F t) + _ = _ at a
  change _ + Module.finrank F (H2 F t) = _ at b
  omega

/-- The value of `d2 x` at each edge, written with the two squares beside it. -/
lemma d2_apply (x : Square → F) (r c : Fin 3) :
    d2 F t x (.inr (r, c)) = x (r, ![2, 0, 1] c) - x (r, c) ∧
    d2 F t x (.inl (r, c)) = x (r, c) -
      (if r = 0 then (if t then -x (2, c.rev) else x (2, c)) else x (![2, 0, 1] r, c)) := by
  constructor <;> cases t <;> fin_cases r <;> fin_cases c <;>
    simp [d2, Fintype.linearCombination_apply, Fintype.sum_prod_type, Fin.sum_univ_three, ed, edge,
      col, Pi.single_apply, Fin.rev] <;> ring

/-- A combination of squares that goes to `0` has all coefficients equal. -/
lemma cycle_const (x : Square → F) (h : d2 F t x = 0) (q : Square) : x q = x (0, 0) := by
  have a := fun r c => (d2_apply F t x r c).1.symm.trans (congrFun h _)
  have b := fun r c => (d2_apply F t x r c).2.symm.trans (congrFun h _)
  have a' : ∀ r c, x (r, c) = x (r, 0) := by
    intro r c
    have a1 := sub_eq_zero.1 (a r 1)
    have a2 := sub_eq_zero.1 (a r 2)
    simp only [Matrix.cons_val] at a1 a2
    fin_cases c
    · rfl
    · exact a1.symm
    · exact a2.symm.trans a1.symm
  have b1 := b 1 0
  have b2 := b 2 0
  simp [sub_eq_zero] at b1 b2
  obtain ⟨r, c⟩ := q
  rw [a' r c]
  fin_cases r
  · rfl
  · exact b1
  · exact b2.trans b1

/-- After the second gluing twice this coefficient is `0`. -/
lemma cycle_twice (x : Square → F) (h : d2 F true x = 0) : 2 * x (0, 0) = 0 := by
  have b := (d2_apply F true x 0 0).2.symm.trans (congrFun h _)
  have c := cycle_const F true x h (2, 2)
  have b' : x (0, 0) + x (2, 2) = 0 := by simpa [Fin.rev] using b
  rw [c] at b'
  linear_combination b'

lemma cycle_one (h : t = false ∨ (2 : F) = 0) : d2 F t (fun _ => 1) = 0 := by
  funext e
  rcases e with ⟨r, c⟩ | ⟨r, c⟩
  · rw [(d2_apply F t _ r c).2]
    rcases h with rfl | h
    · simp
    · have h' : (1 : F) - -1 = 0 := by linear_combination h
      split_ifs <;> simp [h']
  · rw [(d2_apply F t _ r c).1]; simp

lemma h2_one (h : t = false ∨ (2 : F) = 0) : Module.finrank F (H2 F t) = 1 := by
  have e : (d2 F t).ker = Submodule.span F {fun _ => 1} := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_span_singleton]
      exact ⟨x (0, 0), funext fun q => by simp [cycle_const F t x hx q]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact cycle_one F t h
  rw [H2, e]
  exact finrank_span_singleton fun h0 => one_ne_zero (congrFun h0 (0, 0))

/-- Assignment `squared-paper-glued`, note: after the first gluing the dimensions of `H₀`, `H₁`, `H₂`
are `1, 2, 1` for every field. -/
theorem first_gluing : Module.finrank F (H0 F false) = 1 ∧ Module.finrank F (H1 F false) = 2 ∧
    Module.finrank F (H2 F false) = 1 := by
  have h := h2_one F false (Or.inl rfl)
  exact ⟨(d1_rank F false).1, by rw [h1_rank, h], h⟩

/-- Assignment `squared-paper-glued`, note, for every field in which `2 ≠ 0`: after the second gluing
the dimensions are `1, 1, 0`. -/
theorem second_gluing (h : (2 : F) ≠ 0) : Module.finrank F (H0 F true) = 1 ∧
    Module.finrank F (H1 F true) = 1 ∧ Module.finrank F (H2 F true) = 0 := by
  have e : (d2 F true).ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h0 := (mul_eq_zero.1 (cycle_twice F x hx)).resolve_left h
    exact funext fun q => (cycle_const F true x hx q).trans h0
  have h2 : Module.finrank F (H2 F true) = 0 := by rw [H2, e, finrank_bot]
  exact ⟨(d1_rank F true).1, by rw [h1_rank, h2], h2⟩

/-- Assignment `squared-paper-glued`, note: over the real numbers the second gluing gives
`1, 1, 0`. -/
theorem second_gluing_real : Module.finrank ℝ (H0 ℝ true) = 1 ∧
    Module.finrank ℝ (H1 ℝ true) = 1 ∧ Module.finrank ℝ (H2 ℝ true) = 0 :=
  second_gluing ℝ two_ne_zero

/-- Assignment `squared-paper-glued`, note: over the field with two elements the second gluing gives
`1, 2, 1`. -/
theorem second_gluing_two : Module.finrank (ZMod 2) (H0 (ZMod 2) true) = 1 ∧
    Module.finrank (ZMod 2) (H1 (ZMod 2) true) = 2 ∧
    Module.finrank (ZMod 2) (H2 (ZMod 2) true) = 1 := by
  have h := h2_one (ZMod 2) true (Or.inr (by decide))
  exact ⟨(d1_rank _ true).1, by rw [h1_rank, h], h⟩

end Paper

end Arche.Drills.Claims.Sequences
