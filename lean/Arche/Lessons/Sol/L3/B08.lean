import Mathlib

/-!
Worked solutions of the exercises on counting colourings up to symmetry.
-/

namespace Arche.Lessons.Sol.L3.B08

open MulAction Finset Polynomial

attribute [local instance] arrowAction

/-! ### General tools -/

section General
variable {G X : Type*} [Group G] [MulAction G X]

/-- Orbit counting, in a form ready for computation. -/
theorem orbits_eq [Fintype G] [Fintype X] [DecidableEq X] (N : ℕ)
    (h : ∑ g : G, (univ.filter (fun x : X => g • x = x)).card = N * Fintype.card G) :
    Nat.card (orbitRel.Quotient G X) = N := by
  classical
  have b := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have e : ∀ g : G, Fintype.card (fixedBy X g) = (univ.filter (fun x : X => g • x = x)).card := by
    intro g
    exact Fintype.card_of_subtype _ (fun x => by simp [mem_fixedBy])
  rw [sum_congr rfl (fun g _ => e g), h] at b
  rw [Nat.card_eq_fintype_card]
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos b).symm

/-- A colouring is fixed by `g` exactly when it is unchanged by moving the point by `g`. -/
theorem fixed_iff {K : Type*} (g : G) (f : X → K) : g • f = f ↔ ∀ x, f (g • x) = f x := by
  constructor
  · intro h x
    have := congrFun h (g • x)
    change f (g⁻¹ • g • x) = f (g • x) at this
    rw [inv_smul_smul] at this
    exact this.symm
  · intro h
    funext x
    change f (g⁻¹ • x) = f x
    have := h (g⁻¹ • x)
    rw [smul_inv_smul] at this
    exact this.symm

/-- A colouring is fixed by `g` exactly when it is constant on each cycle of `g`. -/
theorem fixed_iff_const {K : Type*} (g : G) (f : X → K) :
    g • f = f ↔ ∀ x, ∀ h : Subgroup.zpowers g, f (h • x) = f x := by
  constructor
  · intro hf x h
    have h1 : g ∈ stabilizer G f := hf
    have h2 : (h : G) ∈ stabilizer G f := (Subgroup.zpowers_le.2 h1) h.2
    exact (fixed_iff (h : G) f).1 h2 x
  · intro h
    exact (fixed_iff g f).2 (fun x => h x ⟨g, Subgroup.mem_zpowers g⟩)

/-- The fixed colourings are the colourings of the set of cycles. -/
noncomputable def fixedEquiv {K : Type*} (g : G) :
    {f : X → K // g • f = f} ≃ (orbitRel.Quotient (Subgroup.zpowers g) X → K) where
  toFun f := Quotient.lift f.1 (fun a b hab => by
    obtain ⟨h, rfl⟩ := hab
    exact (fixed_iff_const g f.1).1 f.2 b h)
  invFun F := ⟨fun x => F (Quotient.mk'' x), (fixed_iff_const g _).2 (fun x h => by
    exact congrArg F (Quotient.sound' ⟨h, rfl⟩))⟩
  left_inv f := rfl
  right_inv F := by
    funext q
    induction q using Quotient.inductionOn
    rfl

theorem card_fixed {K : Type*} [Finite X] [Finite K] (g : G) :
    Nat.card {f : X → K // g • f = f}
      = Nat.card K ^ Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X) := by
  rw [Nat.card_congr (fixedEquiv g), Nat.card_fun]

/-- The cycle of `g` through `x`, computed by `N` steps. -/
def cyc [DecidableEq X] (N : ℕ) (g : G) (x : X) : Finset X :=
  (range N).image (fun k => (fun y => g • y)^[k] x)

/-- The lengths of the cycles of `g`. -/
def lens [DecidableEq X] [Fintype X] (N : ℕ) (g : G) : Multiset ℕ :=
  (univ.image (cyc (X := X) N g)).val.map Finset.card

theorem cyc_eq_orbit [Finite G] [DecidableEq X] (N : ℕ) (g : G) (x : X) (hN : 0 < N)
    (h : (fun y => g • y)^[N] x ∈ cyc N g x) :
    (cyc N g x : Set X) = orbit (Subgroup.zpowers g) x := by
  have closed : ∀ n, (fun y => g • y)^[n] x ∈ cyc N g x := by
    intro n
    induction n with
    | zero => exact mem_image.2 ⟨0, mem_range.2 hN, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk, e⟩ := mem_image.1 ih
      rw [Function.iterate_succ_apply', ← e, ← Function.iterate_succ_apply' (fun y => g • y)]
      rcases Nat.lt_or_ge (k + 1) N with h1 | h1
      · exact mem_image.2 ⟨k + 1, mem_range.2 h1, rfl⟩
      · have : k + 1 = N := by have := mem_range.1 hk; omega
        rw [Nat.succ_eq_add_one, this]; exact h
  have it : ∀ n, (fun y => g • y)^[n] x = g ^ n • x := by
    intro n; rw [smul_iterate]
  ext y
  constructor
  · intro hy
    obtain ⟨k, _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [it]
    exact ⟨⟨g ^ k, pow_mem (Subgroup.mem_zpowers g) k⟩, rfl⟩
  · rintro ⟨⟨a, ha⟩, rfl⟩
    have ha' : a ∈ Submonoid.powers g := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2 ha
    obtain ⟨n, rfl⟩ := ha'
    have := closed n
    rw [it] at this
    exact this

/-- `cyc` computes the cycles, so `lens` lists the lengths of the orbits of `⟨g⟩`. -/
theorem prod_lens {M : Type*} [CommMonoid M] [Finite G] [DecidableEq X] [Fintype X] (N : ℕ) (g : G)
    (hN : 0 < N) (h : ∀ x : X, (fun y => g • y)^[N] x ∈ cyc N g x)
    [Fintype (orbitRel.Quotient (Subgroup.zpowers g) X)] (F : ℕ → M) :
    ((lens (X := X) N g).map F).prod
      = ∏ q : orbitRel.Quotient (Subgroup.zpowers g) X, F (Nat.card q.orbit) := by
  classical
  unfold lens
  rw [Multiset.map_map, Finset.prod_map_val]
  symm
  have key : ∀ x : X, (cyc N g x : Set X)
      = orbitRel.Quotient.orbit (Quotient.mk'' x : orbitRel.Quotient (Subgroup.zpowers g) X) := by
    intro x
    rw [cyc_eq_orbit N g x hN (h x), orbitRel.Quotient.orbit_mk]
  refine prod_bij (fun q _ => cyc N g q.out) ?_ ?_ ?_ ?_
  · intro q _; exact mem_image_of_mem _ (mem_univ _)
  · intro a _ b _ hab
    apply orbitRel.Quotient.orbit_injective
    have ha := key a.out
    have hb := key b.out
    rw [Quotient.out_eq'] at ha hb
    rw [← ha, ← hb, hab]
  · intro c hc
    obtain ⟨x, _, rfl⟩ := mem_image.1 hc
    refine ⟨Quotient.mk'' x, mem_univ _, ?_⟩
    apply Finset.coe_injective
    rw [key, key, Quotient.out_eq']
  · intro q _
    have e := key q.out
    rw [Quotient.out_eq'] at e
    simp only [Function.comp_apply]
    rw [← e]
    simp

/-- Fixed colourings in two colours, weighted by the number of points of colour `1`. -/
theorem sum_fixed_weight [Finite G] [DecidableEq X] [Fintype X] (N : ℕ) (g : G)
    (hN : 0 < N) (h : ∀ x : X, (fun y => g • y)^[N] x ∈ cyc N g x) :
    ∑ f ∈ univ.filter (fun f : X → Fin 2 => g • f = f),
        (Polynomial.X : ℕ[X]) ^ (univ.filter (fun x => f x = 1)).card
      = ((lens (X := X) N g).map (fun l => 1 + (Polynomial.X : ℕ[X]) ^ l)).prod := by
  classical
  rw [prod_lens N g hN h]
  have s : ∀ q : orbitRel.Quotient (Subgroup.zpowers g) X,
      1 + (Polynomial.X : ℕ[X]) ^ Nat.card q.orbit
        = ∑ b : Fin 2, (Polynomial.X : ℕ[X]) ^ (if b = 1 then Nat.card q.orbit else 0) := by
    intro q; rw [Fin.sum_univ_two]; simp
  rw [prod_congr rfl (fun q _ => s q), Fintype.prod_sum]
  rw [sum_subtype (univ.filter (fun f : X → Fin 2 => g • f = f)) (p := fun f => g • f = f)
    (fun f => by simp)]
  refine Fintype.sum_equiv (fixedEquiv g) _ _ (fun f => ?_)
  rw [prod_pow_eq_pow_sum]
  congr 1
  rw [card_eq_sum_ones, sum_filter]
  let m : X → orbitRel.Quotient (Subgroup.zpowers g) X := Quotient.mk''
  rw [← sum_fiberwise univ m]
  refine sum_congr rfl (fun q _ => ?_)
  have hf : ∀ x ∈ univ.filter (fun x => m x = q),
      (if f.1 x = 1 then 1 else 0) = (if (fixedEquiv g f) q = 1 then 1 else 0) := by
    intro x hx
    rw [← (mem_filter.1 hx).2]
    rfl
  have c : (univ.filter (fun x => m x = q)).card = Nat.card q.orbit := by
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_of_subtype _ (fun x => ?_)).symm
    rw [mem_filter, orbitRel.Quotient.mem_orbit]
    simp [m]
  rw [sum_congr rfl hf, sum_const, c]
  split <;> simp

/-- Colourings in two colours with `m` points of colour `1`. -/
def weight (X : Type*) [Fintype X] (m : ℕ) : Type _ :=
  {f : X → Fin 2 // (univ.filter (fun x => f x = 1)).card = m}

instance (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) : DecidableEq (weight X m) :=
  inferInstanceAs (DecidableEq {f : X → Fin 2 // (univ.filter (fun x => f x = 1)).card = m})

instance (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) : Fintype (weight X m) :=
  inferInstanceAs (Fintype {f : X → Fin 2 // (univ.filter (fun x => f x = 1)).card = m})

theorem weight_smul [Fintype X] [DecidableEq X] (g : G) (f : X → Fin 2) :
    (univ.filter (fun x => (g • f) x = 1)).card = (univ.filter (fun x => f x = 1)).card := by
  refine card_bij (fun x _ => g⁻¹ • x) (fun x hx => ?_) (fun a _ b _ h => smul_left_cancel _ h)
    (fun y hy => ⟨g • y, ?_, inv_smul_smul g y⟩)
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    change f (g⁻¹ • g • y) = 1
    rw [inv_smul_smul]; exact hy

instance [Fintype X] [DecidableEq X] (m : ℕ) : MulAction G (weight X m) where
  smul g f := ⟨g • f.1, (weight_smul g f.1).trans f.2⟩
  one_smul f := Subtype.ext (one_smul G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)

/-- Pólya's count for two colours, read off the cycle lengths. -/
theorem orbits_weight [Fintype G] [DecidableEq X] [Fintype X] (N : ℕ) (hN : 0 < N)
    (h : ∀ (g : G) (x : X), (fun y => g • y)^[N] x ∈ cyc N g x) (P : ℕ[X])
    (hP : ∑ g : G, ((lens (X := X) N g).map (fun l => 1 + (Polynomial.X : ℕ[X]) ^ l)).prod
      = C (Fintype.card G) * P) (m : ℕ) :
    Nat.card (orbitRel.Quotient G (weight X m)) = P.coeff m := by
  apply orbits_eq
  rw [sum_congr rfl (fun g _ => (sum_fixed_weight N g hN (h g)).symm)] at hP
  have := congrArg (fun p => p.coeff m) hP
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at this
  rw [mul_comm, ← this]
  refine sum_congr rfl (fun g _ => ?_)
  rw [sum_boole, filter_filter]
  simp only [Nat.cast_id]
  refine card_bij (fun f _ => f.1) (fun f hf => ?_) (fun a _ b _ e => Subtype.ext e)
    (fun f hf => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact ⟨congrArg Subtype.val hf, f.2.symm⟩
  · simp only [mem_filter, mem_univ, true_and] at hf
    exact ⟨⟨f, hf.2.symm⟩, mem_filter.2 ⟨mem_univ _, Subtype.ext hf.1⟩, rfl⟩

theorem orbits_weight_of [Fintype G] [DecidableEq X] [Fintype X] (N : ℕ) (hN : 0 < N)
    (h : ∀ (g : G) (x : X), (fun y => g • y)^[N] x ∈ cyc N g x) (M : Multiset (Multiset ℕ))
    (hM : (univ : Finset G).val.map (fun g => lens (X := X) N g) = M) (P : ℕ[X])
    (hP : (M.map (fun s => (s.map (fun l => 1 + (Polynomial.X : ℕ[X]) ^ l)).prod)).sum
      = C M.card * P) (m : ℕ) :
    Nat.card (orbitRel.Quotient G (weight X m)) = P.coeff m := by
  refine orbits_weight N hN h P ?_ m
  have c : Fintype.card G = M.card := by rw [← hM, Multiset.card_map]; rfl
  rw [c, ← hP, ← hM, Multiset.map_map, Finset.sum_eq_multiset_sum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun _ _ => rfl))

end General

/-! ### The dihedral group on the beads -/

/-- `r j` sends bead `x` to `x - j`, `sr a` sends it to `a - x`: all rotations and reflections. -/
instance dihedralBeads (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  smul g x := match g with
    | .r j => x - j
    | .sr a => a - x
  one_smul x := sub_zero x
  mul_smul a b x := by
    cases a with
    | r i =>
      cases b with
      | r j => show x - (i + j) = x - j - i; ring
      | sr j => show j - i - x = j - x - i; ring
    | sr i =>
      cases b with
      | r j => show i + j - x = i - (x - j); ring
      | sr j => show x - (j - i) = i - (j - x); ring

/-- Atom `x.grp.actions.colourings.02.solution`. -/
theorem colourings02 :
    Nat.card (orbitRel.Quotient (DihedralGroup 6) (ZMod 6 → Fin 2)) = 13 ∧
    Nat.card (orbitRel.Quotient (DihedralGroup 6) (weight (ZMod 6) 2)) = 3 ∧
    Nat.card (orbitRel.Quotient (DihedralGroup 6) (ZMod 6 → Fin 3)) = 92 ∧
    (∀ f : ZMod 6 → Fin 2, (univ.filter (fun x => f x = 1)).card = 2 →
      ∃ g : DihedralGroup 6, g • f = (show ZMod 6 → Fin 2 from ![1, 1, 0, 0, 0, 0]) ∨ g • f = (show ZMod 6 → Fin 2 from ![1, 0, 1, 0, 0, 0])
        ∨ g • f = (show ZMod 6 → Fin 2 from ![1, 0, 0, 1, 0, 0])) := by
  refine ⟨orbits_eq 13 (by decide +kernel), ?_, orbits_eq 92 (by decide +kernel), by decide +kernel⟩
  apply orbits_eq
  decide +kernel

/-- Atom `x.grp.actions.colourings.08.solution`. -/
theorem colourings08 :
    (∀ a : ℕ → ℚ, (1 / 10 : ℚ) * ∑ g : DihedralGroup 5, ((lens (X := ZMod 5) 6 g).map a).prod
      = (1 / 10) * (a 1 ^ 5 + 4 * a 5 + 5 * a 1 * a 2 ^ 2)) ∧
    (∀ g : DihedralGroup 5, ∀ x : ZMod 5,
      (cyc 6 g x : Set (ZMod 5)) = orbit (Subgroup.zpowers g) x) ∧
    Nat.card (orbitRel.Quotient (DihedralGroup 5) (ZMod 5 → Fin 3)) = 39 ∧
    (∀ m : Fin 6, Nat.card (orbitRel.Quotient (DihedralGroup 5) (weight (ZMod 5) m))
      = ![1, 1, 2, 2, 1, 1] m) ∧
    (∀ f : ZMod 5 → Fin 2, (univ.filter (fun x => f x = 1)).card = 2 →
      ∃ g : DihedralGroup 5, g • f = (show ZMod 5 → Fin 2 from ![1, 1, 0, 0, 0]) ∨ g • f = (show ZMod 5 → Fin 2 from ![1, 0, 1, 0, 0])) := by
  have hc : ∀ (g : DihedralGroup 5) (x : ZMod 5), (fun y => g • y)^[6] x ∈ cyc 6 g x := by
    decide +kernel
  have hm : (univ : Finset (DihedralGroup 5)).val.map (lens (X := ZMod 5) 6)
      = Multiset.replicate 1 {1, 1, 1, 1, 1} + Multiset.replicate 4 {5}
        + Multiset.replicate 5 {1, 2, 2} := by decide +kernel
  have hs : ∀ {M : Type} [AddCommMonoid M] (F : Multiset ℕ → M),
      ∑ g : DihedralGroup 5, F (lens (X := ZMod 5) 6 g)
        = F {1, 1, 1, 1, 1} + 4 • F {5} + 5 • F {1, 2, 2} := by
    intro M _ F
    have : ∑ g : DihedralGroup 5, F (lens (X := ZMod 5) 6 g)
        = (((univ : Finset (DihedralGroup 5)).val.map (lens (X := ZMod 5) 6)).map F).sum := by
      rw [Multiset.map_map]; rfl
    rw [this, hm]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, one_smul]
  refine ⟨?_, fun g x => cyc_eq_orbit 6 g x (by norm_num) (hc g x),
    orbits_eq 39 (by decide +kernel), ?_, by decide +kernel⟩
  · intro a
    rw [hs (fun s => (s.map a).prod)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, nsmul_eq_mul]
    push_cast
    ring
  · intro m
    have key := orbits_weight (G := DihedralGroup 5) (X := ZMod 5) 6 (by norm_num) hc
      (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 4
        + Polynomial.X ^ 5) (by
      rw [hs (fun s => (s.map (fun l => 1 + (Polynomial.X : ℕ[X]) ^ l)).prod)]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, nsmul_eq_mul, DihedralGroup.card]
      simp only [map_mul, map_ofNat, Nat.cast_ofNat]
      ring) m
    rw [key]
    fin_cases m <;> simp [coeff_X, coeff_one, coeff_X_pow]

/-! ### Missing step for the cycles of a rotation -/

/-- Atom `x.grp.actions.colourings.04.solution`. -/
theorem colourings04 (n j : ℕ) [NeZero n] :
    addOrderOf (1 : ZMod n) = n ∧
    addOrderOf (j : ZMod n) = n / n.gcd j ∧
    Nat.card (AddSubgroup.zmultiples (j : ZMod n)) = n / n.gcd j ∧
    Nat.card (ZMod n ⧸ AddSubgroup.zmultiples (j : ZMod n)) = n.gcd j ∧
    ∀ i : ZMod n, Nat.card {x : ZMod n | ∃ t : ℤ, x = i + t • (j : ZMod n)} = n / n.gcd j := by
  have o : addOrderOf (j : ZMod n) = n / n.gcd j := ZMod.addOrderOf_coe j (NeZero.ne n)
  have c : Nat.card (AddSubgroup.zmultiples (j : ZMod n)) = n / n.gcd j := by
    rw [Nat.card_zmultiples, o]
  refine ⟨ZMod.addOrderOf_one n, o, c, ?_, ?_⟩
  · have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (AddSubgroup.zmultiples (j : ZMod n))
    rw [c, Nat.card_zmod] at h
    have d : n.gcd j ∣ n := Nat.gcd_dvd_left n j
    have pos : 0 < n / n.gcd j := by rw [← o]; exact addOrderOf_pos _
    have h2 : n.gcd j * (n / n.gcd j) = n := Nat.mul_div_cancel' d
    exact Nat.eq_of_mul_eq_mul_right pos (h.symm.trans h2.symm)
  · intro i
    rw [← c]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun h : AddSubgroup.zmultiples (j : ZMod n) =>
        (⟨i + h.1, by
          obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.1 h.2
          exact ⟨t, by rw [ht]⟩⟩ : {x : ZMod n | ∃ t : ℤ, x = i + t • (j : ZMod n)}))
      ⟨fun a b e => Subtype.ext (add_left_cancel (congrArg Subtype.val e)), ?_⟩)).symm
    rintro ⟨x, t, rfl⟩
    exact ⟨⟨t • (j : ZMod n), AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) t⟩, rfl⟩

/-! ### Ordering the lines of a proof -/

/-- Atom `x.grp.actions.colourings.03.solution`. -/
theorem colourings03 :
    (∀ (G X K : Type) [Group G] [Finite G] [MulAction G X] [Finite X] [Finite K] (g : G),
      (∀ f : X → K, g • f = f ↔ ∀ x, f (g⁻¹ • x) = f x) ∧
      (∀ f : X → K, g • f = f ↔ ∀ x, f (g • x) = f x) ∧
      (∀ f : X → K, g • f = f ↔ ∀ x, ∀ h : Subgroup.zpowers g, f (h • x) = f x) ∧
      Nat.card {f : X → K // g • f = f}
        = Nat.card K ^ Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X)) ∧
    (∃ (g h : Multiplicative (ZMod 4)) (f : ZMod 4 → Fin 2),
      f = (show ZMod 4 → Fin 2 from ![1, 0, 1, 0]) ∧ g • f = f ∧ h • f ≠ f ∧
      (∃ x : ZMod 4, ∃ y ∈ orbit (Multiplicative (ZMod 4)) x, f y ≠ f x) ∧
      (∃ x : ZMod 4, orbit (Subgroup.zpowers g) x ≠ orbit (Multiplicative (ZMod 4)) x)) := by
  constructor
  · intro G X K _ _ _ _ _ g
    exact ⟨fun f => funext_iff, fixed_iff g, fixed_iff_const g, card_fixed g⟩
  · have hfix : (Multiplicative.ofAdd (2 : ZMod 4)) • (show ZMod 4 → Fin 2 from ![1, 0, 1, 0])
        = (show ZMod 4 → Fin 2 from ![1, 0, 1, 0]) := by decide
    refine ⟨Multiplicative.ofAdd 2, Multiplicative.ofAdd 1, (show ZMod 4 → Fin 2 from ![1, 0, 1, 0]), rfl, hfix, by decide,
      ⟨0, 1, ⟨Multiplicative.ofAdd 1, by decide⟩, by decide⟩, ⟨0, fun e => ?_⟩⟩
    have m : (1 : ZMod 4) ∈ orbit (Multiplicative (ZMod 4)) (0 : ZMod 4) :=
      ⟨Multiplicative.ofAdd 1, by decide⟩
    rw [← e] at m
    obtain ⟨k, hk⟩ := m
    have := (fixed_iff_const (Multiplicative.ofAdd (2 : ZMod 4)) _).1 hfix 0 k
    change k • (0 : ZMod 4) = 1 at hk
    rw [hk] at this
    exact absurd this (by decide)

/-! ### The cube -/

/-- The outward normals of the six faces. -/
def nv : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The only matrix that can induce the permutation `s` of the faces. -/
def mof (s : Equiv.Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => nv (s (![0, 2, 4] j)) i

theorem nv_basis : ∀ j : Fin 3, nv (![0, 2, 4] j) = Pi.single j 1 := by decide

/-- The rotations of the cube, as permutations of the faces: those induced by a linear map of
determinant one. -/
def rot : Subgroup (Equiv.Perm (Fin 6)) where
  carrier := {s | ∃ M : Matrix (Fin 3) (Fin 3) ℤ, M.det = 1 ∧ ∀ f, M.mulVec (nv f) = nv (s f)}
  one_mem' := ⟨1, Matrix.det_one, fun f => by simp⟩
  mul_mem' := by
    rintro a b ⟨M, hM, eM⟩ ⟨N, hN, eN⟩
    exact ⟨M * N, by rw [Matrix.det_mul, hM, hN, one_mul],
      fun f => by rw [← Matrix.mulVec_mulVec, eN, eM]; rfl⟩
  inv_mem' := by
    rintro a ⟨M, hM, eM⟩
    refine ⟨M.adjugate, by rw [Matrix.det_adjugate, hM, one_pow], fun f => ?_⟩
    have h := eM (a⁻¹ f)
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
    rw [← Equiv.Perm.coe_inv] at h
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hM, one_smul, Matrix.one_mulVec]

theorem mem_rot (s : Equiv.Perm (Fin 6)) :
    s ∈ rot ↔ (mof s).det = 1 ∧ ∀ f, (mof s).mulVec (nv f) = nv (s f) := by
  constructor
  · rintro ⟨M, hM, eM⟩
    have : M = mof s := by
      ext i j
      have h := congrFun (eM (![0, 2, 4] j)) i
      have c : M.mulVec (nv (![0, 2, 4] j)) = fun i => M i j := by
        rw [nv_basis j, Matrix.mulVec_single_one]; rfl
      rw [c] at h
      exact h
    rw [← this]; exact ⟨hM, eM⟩
  · intro h; exact ⟨mof s, h⟩

instance : DecidablePred (· ∈ rot) := fun s => decidable_of_iff _ (mem_rot s).symm

/-- The half turn about the axis through `(1,1,0)` and `(-1,-1,0)`. -/
def edgeTurn : Equiv.Perm (Fin 6) := Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 5

set_option maxHeartbeats 4000000 in
/-- Atom `x.grp.actions.colourings.05.solution`. -/
theorem colourings05 :
    Nat.card rot = 24 ∧
    (univ.filter (fun g : rot => lens (X := Fin 6) 6 g = {1, 1, 1, 1, 1, 1})).card = 1 ∧
    (univ.filter (fun g : rot => lens (X := Fin 6) 6 g = {1, 1, 4})).card = 6 ∧
    (univ.filter (fun g : rot => lens (X := Fin 6) 6 g = {1, 1, 2, 2})).card = 3 ∧
    (univ.filter (fun g : rot => lens (X := Fin 6) 6 g = {3, 3})).card = 8 ∧
    (univ.filter (fun g : rot => lens (X := Fin 6) 6 g = {2, 2, 2})).card = 6 ∧
    (edgeTurn ∈ rot ∧
      (∀ f, nv (edgeTurn f) = ![nv f 1, nv f 0, -nv f 2]) ∧
      (∀ f, edgeTurn f ≠ f) ∧ orderOf edgeTurn = 2 ∧ lens (X := Fin 6) 6 edgeTurn = {2, 2, 2}) ∧
    (2 ^ 6 + 6 * 2 ^ 3 + 3 * 2 ^ 4 + 8 * 2 ^ 2 + 6 * 2 ^ 3 = 240 ∧ 240 / 24 = 10) ∧
    Nat.card (orbitRel.Quotient rot (Fin 6 → Fin 2)) = 10 ∧
    (∀ m : Fin 7, Nat.card (orbitRel.Quotient rot (weight (Fin 6) m))
      = ![1, 1, 2, 2, 2, 1, 1] m) := by
  have hm : (univ : Finset rot).val.map (fun g => lens (X := Fin 6) 6 g)
      = Multiset.replicate 1 {1, 1, 1, 1, 1, 1} + Multiset.replicate 6 {1, 1, 4}
        + Multiset.replicate 3 {1, 1, 2, 2} + Multiset.replicate 8 {3, 3}
        + Multiset.replicate 6 {2, 2, 2} := by decide +kernel
  have hc : ∀ (g : rot) (x : Fin 6), (fun y => g • y)^[6] x ∈ cyc 6 g x := by
    decide +kernel
  have hcard : Fintype.card rot = 24 := by
    have := congrArg Multiset.card hm
    simpa using this
  refine ⟨by rw [Nat.card_eq_fintype_card]; exact hcard, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, by norm_num,
    orbits_eq 10 (by decide +kernel), ?_⟩
  · refine ⟨(mem_rot _).2 (by decide +kernel), by decide, by decide, ?_, by decide +kernel⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · intro m
    have key := orbits_weight_of (G := rot) (X := Fin 6) 6 (by norm_num) hc _ hm
      (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4
        + Polynomial.X ^ 5 + Polynomial.X ^ 6) (by
      simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
        Multiset.sum_replicate, Multiset.card_add, Multiset.card_replicate, one_smul]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, nsmul_eq_mul]
      simp only [map_ofNat, Nat.cast_ofNat, Nat.reduceAdd]
      ring) m
    rw [key]
    fin_cases m <;> simp [coeff_X, coeff_one, coeff_X_pow]

/-! ### True or false -/

/-- Each map `x ↦ a - x` is a rotation when there are one or two beads. -/
theorem refl_is_rot (n : ℕ) (hn : n = 1 ∨ n = 2) (a : ZMod n) :
    ∃ j : ZMod n, ∀ x : ZMod n, a - x = x + j := by
  rcases hn with rfl | rfl <;> revert a <;> decide

theorem lower_bound (G X K : Type) [Group G] [Finite G] [MulAction G X] [Finite X] [Finite K] :
    Nat.card K ^ Nat.card X ≤ Nat.card (orbitRel.Quotient G (X → K)) * Nat.card G := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient G (X → K))
  rw [← Nat.card_fun, Nat.card_congr (selfEquivSigmaOrbits' G (X → K)), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := orbitRel.Quotient G (X → K))]
  refine le_trans (sum_le_card_nsmul univ _ (Nat.card G) (fun q _ => ?_)) (by simp)
  induction q using Quotient.inductionOn with
  | h f =>
    rw [orbitRel.Quotient.orbit_mk]
    exact Nat.card_le_card_of_surjective (fun g : G => (⟨g • f, mem_orbit f g⟩ : orbit G f))
      (fun ⟨y, g, hg⟩ => ⟨g, Subtype.ext hg⟩)

theorem leading_term (G X : Type) [Group G] [Fintype G] [MulAction G X] [Finite X] :
    ∃ P : ℚ[X],
      (∀ (K : Type) [Finite K], (Nat.card (orbitRel.Quotient G (X → K)) : ℚ)
        = P.eval (Nat.card K : ℚ)) ∧
      P.natDegree = Nat.card X ∧
      P.leadingCoeff = (Nat.card {g : G // ∀ x : X, g • x = x} : ℚ) / Nat.card G := by
  classical
  have := Fintype.ofFinite X
  let c : G → ℕ := fun g => Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X)
  let P : ℚ[X] := C ((Nat.card G : ℚ)⁻¹) * ∑ g : G, Polynomial.X ^ c g
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have le : ∀ g, c g ≤ Nat.card X := fun g =>
    Nat.card_le_card_of_surjective _ Quotient.mk''_surjective
  have iffk : ∀ g, c g = Nat.card X ↔ ∀ x : X, g • x = x := by
    intro g
    constructor
    · intro h x
      have inj : Function.Injective
          (Quotient.mk'' : X → orbitRel.Quotient (Subgroup.zpowers g) X) :=
        (Nat.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk''_surjective, h.symm⟩ |>.1
      apply inj
      exact Quotient.sound' ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩
    · intro h
      refine (Nat.card_eq_of_bijective
        (Quotient.mk'' : X → orbitRel.Quotient (Subgroup.zpowers g) X)
        ⟨fun a b e => ?_, Quotient.mk''_surjective⟩).symm
      obtain ⟨⟨k, hk⟩, rfl⟩ := Quotient.exact' e
      have : g ∈ stabilizer G b := h b
      exact (Subgroup.zpowers_le.2 this) hk
  have coeffN : P.coeff (Nat.card X)
      = (Nat.card {g : G // ∀ x : X, g • x = x} : ℚ) / Nat.card G := by
    simp only [P, coeff_C_mul, finsetSum_coeff, coeff_X_pow]
    rw [sum_boole, div_eq_inv_mul]
    congr 2
    rw [Nat.card_eq_fintype_card (α := {g : G // ∀ x : X, g • x = x}), Fintype.card_subtype]
    congr 1
    ext g
    rw [mem_filter, mem_filter, ← iffk, eq_comm]
  have kpos : (Nat.card {g : G // ∀ x : X, g • x = x} : ℚ) / Nat.card G ≠ 0 := by
    refine div_ne_zero ?_ hG
    have : Nonempty {g : G // ∀ x : X, g • x = x} := ⟨⟨1, one_smul G⟩⟩
    exact_mod_cast Nat.card_pos.ne'
  have deg : P.natDegree = Nat.card X := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [coeffN]; exact kpos)
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ (fun g _ => ?_))
    rw [natDegree_X_pow]; exact le g
  refine ⟨P, fun K _ => ?_, deg, by rw [leadingCoeff, deg, coeffN]⟩
  have := Fintype.ofFinite K
  have N := orbits_eq (G := G) (X := X → K)
    (Nat.card (orbitRel.Quotient G (X → K))) (by
      have b := sum_card_fixedBy_eq_card_orbits_mul_card_group G (X → K)
      have e : ∀ g : G, Fintype.card (fixedBy (X → K) g)
          = (univ.filter (fun f : X → K => g • f = f)).card :=
        fun g => Fintype.card_of_subtype _ (fun x => by simp [mem_fixedBy])
      rw [sum_congr rfl (fun g _ => e g)] at b
      rw [Nat.card_eq_fintype_card]
      exact b)
  have b : ∑ g : G, Nat.card K ^ c g
      = Nat.card (orbitRel.Quotient G (X → K)) * Nat.card G := by
    have b := sum_card_fixedBy_eq_card_orbits_mul_card_group G (X → K)
    rw [Nat.card_eq_fintype_card (α := orbitRel.Quotient G (X → K)),
      Nat.card_eq_fintype_card (α := G), ← b]
    refine sum_congr rfl (fun g _ => ?_)
    rw [← Nat.card_eq_fintype_card]
    exact (card_fixed g).symm
  have bq := congrArg (fun m : ℕ => (m : ℚ)) b
  push_cast at bq
  simp only [P, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
  rw [bq]
  field_simp

/-- The vertices of a square move, and with them the two diagonals (vertex mod 2). -/
instance diag : MulAction (DihedralGroup 4) (ZMod 2) where
  smul g x := match g with
    | .r j => x - ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) j
    | .sr a => ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) a - x
  one_smul x := by
    show x - ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) 0 = x
    rw [map_zero, sub_zero]
  mul_smul a b x := by
    cases a with
    | r i =>
      cases b with
      | r j =>
        show x - ZMod.castHom _ (ZMod 2) (i + j)
          = x - ZMod.castHom _ (ZMod 2) j - ZMod.castHom _ (ZMod 2) i
        rw [map_add]; ring
      | sr j =>
        show ZMod.castHom _ (ZMod 2) (j - i) - x
          = ZMod.castHom _ (ZMod 2) j - x - ZMod.castHom _ (ZMod 2) i
        rw [map_sub]; ring
    | sr i =>
      cases b with
      | r j =>
        show ZMod.castHom _ (ZMod 2) (i + j) - x
          = ZMod.castHom _ (ZMod 2) i - (x - ZMod.castHom _ (ZMod 2) j)
        rw [map_add]; ring
      | sr j =>
        show x - ZMod.castHom _ (ZMod 2) (j - i)
          = ZMod.castHom _ (ZMod 2) i - (ZMod.castHom _ (ZMod 2) j - x)
        rw [map_sub]; ring

theorem diag_witness :
    Nat.card {g : DihedralGroup 4 // ∀ x : ZMod 2, g • x = x} = 4 ∧
    Nat.card {g : DihedralGroup 4 // ∀ x : ZMod 2, g • x ≠ x} = 4 ∧
    ∀ k : ℕ, 2 * Nat.card (orbitRel.Quotient (DihedralGroup 4) (ZMod 2 → Fin k)) = k ^ 2 + k := by
  have h1 : (univ.filter (fun g : DihedralGroup 4 => ∀ x : ZMod 2, g • x = x)).card = 4 := by
    decide +kernel
  have h2 : (univ.filter (fun g : DihedralGroup 4 => ¬ ∀ x : ZMod 2, g • x = x)).card = 4 := by
    decide +kernel
  have dich : ∀ (g : DihedralGroup 4), ¬ (∀ x : ZMod 2, g • x = x) → ∀ x : ZMod 2, g • x = x + 1 := by
    decide +kernel
  refine ⟨?_, ?_, fun k => ?_⟩
  · refine Nat.card_eq_fintype_card.trans (Eq.trans ?_ h1)
    exact Fintype.card_of_subtype _ (fun g => by simp)
  · have e : ∀ g : DihedralGroup 4, (∀ x : ZMod 2, g • x ≠ x) ↔ ¬ ∀ x : ZMod 2, g • x = x := by
      decide +kernel
    refine Nat.card_eq_fintype_card.trans (Eq.trans ?_ h2)
    exact Fintype.card_of_subtype _ (fun g => by rw [mem_filter, e]; simp)
  · have triv : ∀ g : DihedralGroup 4, (∀ x : ZMod 2, g • x = x) →
        (univ.filter (fun f : ZMod 2 → Fin k => g • f = f)).card = k ^ 2 := by
      intro g hg
      rw [filter_true_of_mem (fun f _ => (fixed_iff g f).2 (fun x => by rw [hg])), card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have swp : ∀ g : DihedralGroup 4, ¬ (∀ x : ZMod 2, g • x = x) →
        (univ.filter (fun f : ZMod 2 → Fin k => g • f = f)).card = k := by
      intro g hg
      have e : univ.filter (fun f : ZMod 2 → Fin k => g • f = f)
          = univ.image (fun a : Fin k => fun _ : ZMod 2 => a) := by
        ext f
        simp only [mem_filter, mem_univ, true_and, mem_image]
        rw [fixed_iff]
        constructor
        · intro h
          refine ⟨f 0, funext (fun x => ?_)⟩
          have h0 : f 1 = f 0 := by
            have := h 0
            rwa [dich g hg] at this
          have : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
          rcases this x with rfl | rfl
          · rfl
          · exact h0.symm
        · rintro ⟨a, rfl⟩ x; rfl
      rw [e, card_image_of_injective _ (fun a b h => congrFun h 0), card_univ, Fintype.card_fin]
    have key : ∑ g : DihedralGroup 4, (univ.filter (fun f : ZMod 2 → Fin k => g • f = f)).card
        = 4 * k ^ 2 + 4 * k := by
      rw [← sum_filter_add_sum_filter_not univ (fun g : DihedralGroup 4 => ∀ x : ZMod 2, g • x = x),
        sum_congr rfl (fun g hg => triv g (mem_filter.1 hg).2),
        sum_congr rfl (fun g hg => swp g (mem_filter.1 hg).2), sum_const, sum_const, h1, h2]
      simp
    have even : 2 ∣ k ^ 2 + k := by
      have := Nat.even_mul_succ_self k
      rw [mul_add, mul_one, ← pow_two] at this
      exact this.two_dvd
    have := orbits_eq (G := DihedralGroup 4) (X := ZMod 2 → Fin k) ((k ^ 2 + k) / 2) (by
      rw [key, DihedralGroup.card]
      obtain ⟨t, ht⟩ := even
      rw [ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      omega)
    rw [this]
    exact Nat.mul_div_cancel' even

theorem same_numbers (G X K : Type) [Group G] [MulAction G X] [Finite X] [DecidableEq K]
    (g : G) (f : X → K) (j : K) :
    Nat.card {x : X // (g • f) x = j} = Nat.card {x : X // f x = j} :=
  Nat.card_congr ((MulAction.toPerm g⁻¹ : Equiv.Perm X).subtypeEquiv (fun _ => Iff.rfl))

theorem prime_case (G X : Type) [Group G] [MulAction G X] [Finite X]
    (p : ℕ) (hp : p.Prime) (hG : Nat.card G = p) (hfix : ∀ x : X, ∃ g : G, g • x ≠ x)
    (K : Type) [Finite K] :
    let n := Nat.card X
    let k := Nat.card K
    p ∣ n ∧ p ∣ k ^ n - k ^ (n / p) ∧
      Nat.card (orbitRel.Quotient G (X → K)) = (k ^ n - k ^ (n / p)) / p + k ^ (n / p) := by
  classical
  intro n k
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact hp.ne_zero)
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have := Fintype.ofFinite K
  -- every non-identity element has `n / p` cycles, each of length `p`
  have cyc_p : ∀ g : G, g ≠ 1 →
      n = p * Nat.card (orbitRel.Quotient (Subgroup.zpowers g) X) := by
    intro g hg
    have top : Subgroup.zpowers g = ⊤ := zpowers_eq_top_of_prime_card hG hg
    have osize : ∀ q : orbitRel.Quotient (Subgroup.zpowers g) X, Nat.card q.orbit = p := by
      intro q
      induction q using Quotient.inductionOn with
      | h x =>
        rw [orbitRel.Quotient.orbit_mk]
        have stab : stabilizer (Subgroup.zpowers g) x = ⊥ := by
          have hs : stabilizer G x = ⊥ := by
            have : (stabilizer G x) = ⊥ ∨ stabilizer G x = ⊤ :=
              Subgroup.eq_bot_or_eq_top_of_prime_card (hp := ⟨hG ▸ hp⟩) _
            refine this.resolve_right (fun h => ?_)
            obtain ⟨a, ha⟩ := hfix x
            exact ha (show a ∈ stabilizer G x by rw [h]; trivial)
          rw [eq_bot_iff]
          rintro ⟨a, ha⟩ h
          have : a ∈ stabilizer G x := h
          rw [hs, Subgroup.mem_bot] at this
          exact Subgroup.mem_bot.2 (Subtype.ext this)
        rw [Nat.card_congr (orbitEquivQuotientStabilizer (Subgroup.zpowers g) x), stab,
          ← Subgroup.index_eq_card, Subgroup.index_bot, top, Subgroup.card_top, hG]
    have := Fintype.ofFinite (orbitRel.Quotient (Subgroup.zpowers g) X)
    show Nat.card X = _
    rw [Nat.card_congr (selfEquivSigmaOrbits' (Subgroup.zpowers g) X), Nat.card_sigma,
      sum_congr rfl (fun q _ => osize q), sum_const, card_univ, smul_eq_mul,
      Nat.card_eq_fintype_card, mul_comm]
  have nontriv : ∃ g : G, g ≠ 1 := by
    have : 1 < Fintype.card G := by rw [← Nat.card_eq_fintype_card, hG]; exact hp.one_lt
    exact Fintype.exists_ne_of_one_lt_card this 1
  obtain ⟨g0, hg0⟩ := nontriv
  have dvd : p ∣ n := ⟨_, cyc_p g0 hg0⟩
  have fixcount : ∀ g : G, g ≠ 1 →
      (univ.filter (fun f : X → K => g • f = f)).card = k ^ (n / p) := by
    intro g hg
    have e : (univ.filter (fun f : X → K => g • f = f)).card
        = Nat.card {f : X → K // g • f = f} := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
    rw [e, card_fixed]
    congr 1
    conv_rhs => rw [cyc_p g hg]
    rw [Nat.mul_div_cancel_left _ hp.pos]
  have one : (univ.filter (fun f : X → K => (1 : G) • f = f)).card = k ^ n := by
    rw [filter_true_of_mem (fun f _ => one_smul G f), card_univ, Fintype.card_fun]
    simp only [k, n, Nat.card_eq_fintype_card]
  have total : ∑ g : G, (univ.filter (fun f : X → K => g • f = f)).card
      = k ^ n + (p - 1) * k ^ (n / p) := by
    rw [← add_sum_erase univ _ (mem_univ (1 : G)), one,
      sum_congr rfl (fun g hg => fixcount g (mem_erase.1 hg).1), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, hG, smul_eq_mul]
  have le : k ^ (n / p) ≤ k ^ n := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · simp [hn]
      · have : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn dvd) hp.pos
        rw [h0, zero_pow this.ne', zero_pow hn.ne']
    · exact Nat.pow_le_pow_right h0 (Nat.div_le_self _ _)
  -- `p` divides the difference, by orbit counting
  have b := sum_card_fixedBy_eq_card_orbits_mul_card_group G (X → K)
  have e : ∀ g : G, Fintype.card (fixedBy (X → K) g)
      = (univ.filter (fun f : X → K => g • f = f)).card :=
    fun g => Fintype.card_of_subtype _ (fun x => by simp [mem_fixedBy])
  rw [sum_congr rfl (fun g _ => e g), total, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, hG] at b
  set N := Nat.card (orbitRel.Quotient G (X → K))
  set a := k ^ n
  set c := k ^ (n / p)
  have split : (p - 1) * c + c = p * c := by
    rw [← Nat.succ_mul]; congr 1; have := hp.pos; omega
  have cN : c ≤ N := by
    have h1 : p * c ≤ N * p := by rw [← b, ← split]; omega
    rw [mul_comm] at h1
    exact Nat.le_of_mul_le_mul_right h1 hp.pos
  have diff : a - c = p * (N - c) := by
    rw [Nat.mul_sub, mul_comm p N, ← b]
    omega
  refine ⟨dvd, ⟨_, diff⟩, ?_⟩
  rw [diff, Nat.mul_div_cancel_left _ hp.pos]
  omega

/-- Atom `x.grp.actions.colourings.06.solution`. -/
theorem colourings06 :
    -- (a)
    ((∀ n : ℕ, (n = 1 ∨ n = 2) → ∀ a : ZMod n, ∃ j : ZMod n, ∀ x : ZMod n, a - x = x + j) ∧
     (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      Nat.card (orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin 2))
        = Nat.card (orbitRel.Quotient (DihedralGroup n) (ZMod n → Fin 2))) ∧
     Nat.card (orbitRel.Quotient (Multiplicative (ZMod 3)) (ZMod 3 → Fin 2)) = 4 ∧
     Nat.card (orbitRel.Quotient (Multiplicative (ZMod 4)) (ZMod 4 → Fin 2)) = 6 ∧
     Nat.card (orbitRel.Quotient (Multiplicative (ZMod 5)) (ZMod 5 → Fin 2)) = 8) ∧
    -- (b)
    (∀ (G X K : Type) [Group G] [Finite G] [MulAction G X] [Finite X] [Finite K],
      Nat.card K ^ Nat.card X ≤ Nat.card (orbitRel.Quotient G (X → K)) * Nat.card G) ∧
    -- (c)
    ((∀ (G X : Type) [Group G] [Fintype G] [MulAction G X] [Finite X], ∃ P : ℚ[X],
        (∀ (K : Type) [Finite K], (Nat.card (orbitRel.Quotient G (X → K)) : ℚ)
          = P.eval (Nat.card K : ℚ)) ∧
        P.natDegree = Nat.card X ∧
        P.leadingCoeff = (Nat.card {g : G // ∀ x : X, g • x = x} : ℚ) / Nat.card G) ∧
     (Nat.card {g : DihedralGroup 4 // ∀ x : ZMod 2, g • x = x} = 4 ∧
      Nat.card {g : DihedralGroup 4 // ∀ x : ZMod 2, g • x ≠ x} = 4 ∧
      (∀ k : ℕ, 2 * Nat.card (orbitRel.Quotient (DihedralGroup 4) (ZMod 2 → Fin k)) = k ^ 2 + k) ∧
      ¬ ∃ P : ℚ[X],
        (∀ k : ℕ, (Nat.card (orbitRel.Quotient (DihedralGroup 4) (ZMod 2 → Fin k)) : ℚ)
          = P.eval (k : ℚ)) ∧
        P.natDegree = Nat.card (ZMod 2) ∧
        P.leadingCoeff = 1 / (Nat.card (DihedralGroup 4) : ℚ))) ∧
    -- (d)
    (∀ (G X K : Type) [Group G] [MulAction G X] [Finite X] [DecidableEq K] (g : G) (f : X → K)
      (j : K), Nat.card {x : X // (g • f) x = j} = Nat.card {x : X // f x = j}) ∧
    -- (e)
    (∀ (G X : Type) [Group G] [MulAction G X] [Finite X] (p : ℕ), p.Prime → Nat.card G = p →
      (∀ x : X, ∃ g : G, g • x ≠ x) → ∀ (K : Type) [Finite K],
      p ∣ Nat.card X ∧ p ∣ Nat.card K ^ Nat.card X - Nat.card K ^ (Nat.card X / p) ∧
        Nat.card (orbitRel.Quotient G (X → K))
          = (Nat.card K ^ Nat.card X - Nat.card K ^ (Nat.card X / p)) / p
            + Nat.card K ^ (Nat.card X / p)) := by
  have c1 : Nat.card (orbitRel.Quotient (Multiplicative (ZMod 1)) (ZMod 1 → Fin 2)) = 2 :=
    orbits_eq 2 (by decide +kernel)
  have c2 : Nat.card (orbitRel.Quotient (Multiplicative (ZMod 2)) (ZMod 2 → Fin 2)) = 3 :=
    orbits_eq 3 (by decide +kernel)
  have c3 : Nat.card (orbitRel.Quotient (Multiplicative (ZMod 3)) (ZMod 3 → Fin 2)) = 4 :=
    orbits_eq 4 (by decide +kernel)
  have c4 : Nat.card (orbitRel.Quotient (Multiplicative (ZMod 4)) (ZMod 4 → Fin 2)) = 6 :=
    orbits_eq 6 (by decide +kernel)
  have c5 : Nat.card (orbitRel.Quotient (Multiplicative (ZMod 5)) (ZMod 5 → Fin 2)) = 8 :=
    orbits_eq 8 (by decide +kernel)
  have d1 : Nat.card (orbitRel.Quotient (DihedralGroup 1) (ZMod 1 → Fin 2)) = 2 :=
    orbits_eq 2 (by decide +kernel)
  have d2 : Nat.card (orbitRel.Quotient (DihedralGroup 2) (ZMod 2 → Fin 2)) = 3 :=
    orbits_eq 3 (by decide +kernel)
  have d3 : Nat.card (orbitRel.Quotient (DihedralGroup 3) (ZMod 3 → Fin 2)) = 4 :=
    orbits_eq 4 (by decide +kernel)
  have d4 : Nat.card (orbitRel.Quotient (DihedralGroup 4) (ZMod 4 → Fin 2)) = 6 :=
    orbits_eq 6 (by decide +kernel)
  have d5 : Nat.card (orbitRel.Quotient (DihedralGroup 5) (ZMod 5 → Fin 2)) = 8 :=
    orbits_eq 8 (by decide +kernel)
  refine ⟨⟨refl_is_rot, ?_, c3, c4, c5⟩, lower_bound, ⟨leading_term, ?_⟩, same_numbers, ?_⟩
  · intro n h1 h5
    interval_cases n
    · rw [c1, d1]
    · rw [c2, d2]
    · rw [c3, d3]
    · rw [c4, d4]
    · rw [c5, d5]
  · obtain ⟨w1, w2, w3⟩ := diag_witness
    refine ⟨w1, w2, w3, ?_⟩
    rintro ⟨P, hP, hdeg, hlead⟩
    have Q : P = C (1 / 2 : ℚ) * (Polynomial.X ^ 2 + Polynomial.X) := by
      refine eq_of_infinite_eval_eq _ _
        ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_)
      rintro _ ⟨k, rfl⟩
      have h := congrArg (fun m : ℕ => (m : ℚ)) (w3 k)
      push_cast at h
      simp only [Set.mem_ofPred_eq, eval_mul, eval_C, eval_add, eval_pow, eval_X, ← hP k]
      linarith
    have l : P.leadingCoeff = 1 / 2 := by
      have m : (Polynomial.X ^ 2 + Polynomial.X : ℚ[X]).Monic :=
        monic_X_pow_add (by rw [degree_X]; exact_mod_cast one_lt_two)
      rw [Q, leadingCoeff_mul, leadingCoeff_C, m.leadingCoeff, mul_one]
    rw [l, DihedralGroup.nat_card] at hlead
    norm_num at hlead
  · intro G X _ _ _ p hp hG hfix K _
    exact prime_case G X p hp hG hfix K

/-! ### Necklaces and mirror images -/

/-- An involution on a finite set: the points number the classes plus the two-element classes. -/
theorem involution_count {Q : Type*} [Fintype Q] [DecidableEq Q] (s : Q → Q)
    (hs : Function.Involutive s) :
    Fintype.card Q = (univ.image (fun q => ({q, s q} : Finset Q))).card
      + ((univ.filter (fun q => s q ≠ q)).image (fun q => ({q, s q} : Finset Q))).card := by
  have fib : ∀ q, univ.filter (fun a => ({a, s a} : Finset Q) = {q, s q}) = {q, s q} := by
    intro q
    ext a
    rw [mem_filter]
    constructor
    · rintro ⟨_, h⟩
      rw [← h]; exact mem_insert_self _ _
    · intro h
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.1 h with rfl | h
      · rfl
      · rw [mem_singleton.1 h, hs q, pair_comm]
  have h1 := card_eq_sum_card_image (fun q => ({q, s q} : Finset Q)) univ
  rw [card_univ] at h1
  have h2 : (univ.filter (fun q => s q ≠ q)).image (fun q => ({q, s q} : Finset Q))
      = (univ.image (fun q => ({q, s q} : Finset Q))).filter (fun c => c.card = 2) := by
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, card_pair (Ne.symm ha)⟩
    · rintro ⟨⟨a, rfl⟩, h⟩
      refine ⟨a, fun e => ?_, rfl⟩
      rw [e] at h
      simp at h
  rw [h1, h2, card_eq_sum_ones (univ.image (fun q => ({q, s q} : Finset Q))), card_filter,
    ← sum_add_distrib]
  refine sum_congr rfl (fun c hc => ?_)
  obtain ⟨q, _, rfl⟩ := mem_image.1 hc
  rw [fib]
  by_cases h : s q = q
  · rw [h]; simp
  · rw [card_pair (Ne.symm h)]; simp

/-- For all `n` and `k`: necklaces = bracelets + pairs of distinct mirror images. -/
theorem necklaces_bracelets (n k : ℕ) [NeZero n] :
    ∃ s : orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k) →
        orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k),
      Function.Involutive s ∧
      (∀ f : ZMod n → Fin k, s (Quotient.mk'' f) = Quotient.mk'' (fun x => f (-x))) ∧
      ∃ P : ℕ,
        Nat.card (orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k))
          = Nat.card (orbitRel.Quotient (DihedralGroup n) (ZMod n → Fin k)) + P ∧
        P = Nat.card {c : Set (orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k)) //
          ∃ q, s q ≠ q ∧ c = {q, s q}} := by
  classical
  let R := Multiplicative (ZMod n)
  let C := ZMod n → Fin k
  have rotval : ∀ (j : R) (f : C) (x : ZMod n), (j • f) x = f (-(Multiplicative.toAdd j) + x) :=
    fun _ _ _ => rfl
  let mir : C → C := fun f x => f (-x)
  have mirw : ∀ a b : C, orbitRel R C a b → orbitRel R C (mir a) (mir b) := by
    rintro a b ⟨j, rfl⟩
    refine ⟨j⁻¹, funext (fun x => ?_)⟩
    change (j⁻¹ • mir b) x = (j • b) (-x)
    rw [rotval, rotval]
    show b (-(-(-(Multiplicative.toAdd j)) + x)) = b (-(Multiplicative.toAdd j) + -x)
    congr 1; ring
  let s : orbitRel.Quotient R C → orbitRel.Quotient R C := Quotient.map' mir mirw
  have hs : Function.Involutive s := by
    intro q
    induction q using Quotient.inductionOn with
    | h f =>
      change Quotient.mk'' (mir (mir f)) = Quotient.mk'' f
      congr 1
      funext x; simp [mir]
  refine ⟨s, hs, fun f => rfl, ?_⟩
  have := Fintype.ofFinite (orbitRel.Quotient R C)
  refine ⟨((univ.filter (fun q => s q ≠ q)).image
    (fun q => ({q, s q} : Finset (orbitRel.Quotient R C)))).card, ?_, ?_⟩
  swap
  · change _ = Nat.card {c : Set (orbitRel.Quotient R C) // ∃ q, s q ≠ q ∧ c = {q, s q}}
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.ofBijective (fun c => ⟨(c.1 : Set _), ?_⟩) ⟨?_, ?_⟩)
    · obtain ⟨q, hq, e⟩ := mem_image.1 c.2
      exact ⟨q, (mem_filter.1 hq).2, by rw [← e, coe_pair]⟩
    · intro a b h
      exact Subtype.ext (coe_injective (congrArg Subtype.val h))
    · rintro ⟨c, q, hq, rfl⟩
      exact ⟨⟨{q, s q}, mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩, rfl⟩⟩,
        Subtype.ext (coe_pair ..)⟩
  rw [Nat.card_eq_fintype_card, involution_count s hs]
  congr 1
  -- bracelets are the necklaces up to mirror image
  rw [← Nat.card_eq_finsetCard]
  have rot_in : ∀ (j : R) (f : C), (DihedralGroup.r (-(Multiplicative.toAdd j))) • f = j • f := by
    intro j f
    funext x
    change f ((DihedralGroup.r (-(Multiplicative.toAdd j)))⁻¹ • x) = f (-(Multiplicative.toAdd j) + x)
    rw [DihedralGroup.inv_r]
    change f (x - - -(Multiplicative.toAdd j)) = _
    congr 1; ring
  have mir_in : ∀ f : C, (DihedralGroup.sr (0 : ZMod n)) • f = mir f := by
    intro f
    funext x
    change f (0 - x) = f (-x)
    rw [zero_sub]
  let cl : C → Finset (orbitRel.Quotient R C) := fun f => {Quotient.mk'' f, s (Quotient.mk'' f)}
  have mem_cl : ∀ f g : C, Quotient.mk'' g ∈ cl f → orbitRel (DihedralGroup n) C g f := by
    intro f g h
    rcases mem_insert.1 h with h | h
    · obtain ⟨j, hj⟩ := Quotient.exact' h
      exact ⟨_, (rot_in j f).trans hj⟩
    · rw [mem_singleton] at h
      change _ = Quotient.mk'' (mir f) at h
      obtain ⟨j, hj⟩ := Quotient.exact' h
      refine ⟨DihedralGroup.r (-(Multiplicative.toAdd j)) * DihedralGroup.sr 0, ?_⟩
      change (_ * _) • f = g
      rw [mul_smul, mir_in, rot_in]
      exact hj
  have cl_smul : ∀ (d : DihedralGroup n) (f : C), cl (d • f) = cl f := by
    intro d f
    have rq : ∀ (j : ZMod n) (h : C), (Quotient.mk'' (DihedralGroup.r j • h) :
        orbitRel.Quotient R C) = Quotient.mk'' h := by
      intro j h
      refine Quotient.sound' ⟨Multiplicative.ofAdd (-j), ?_⟩
      have := rot_in (Multiplicative.ofAdd (-j)) h
      rw [toAdd_ofAdd, neg_neg] at this
      exact this.symm
    have rc : ∀ (j : ZMod n) (h : C), cl (DihedralGroup.r j • h) = cl h := by
      intro j h; simp only [cl, rq]
    have mc : ∀ h : C, cl (mir h) = cl h := by
      intro h
      change ({s (Quotient.mk'' h), s (s (Quotient.mk'' h))} : Finset _) = _
      rw [hs, pair_comm]
    cases d with
    | r j => exact rc j f
    | sr a =>
      have e : DihedralGroup.sr a = DihedralGroup.sr 0 * DihedralGroup.r a := by
        rw [DihedralGroup.sr_mul_r, zero_add]
      rw [e, mul_smul, mir_in, mc, rc]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (s := orbitRel (DihedralGroup n) C)
      (fun f => (⟨cl f, mem_image.2 ⟨Quotient.mk'' f, mem_univ _, rfl⟩⟩ :
        univ.image (fun q => ({q, s q} : Finset (orbitRel.Quotient R C)))))
      (fun a b h => by
        obtain ⟨d, rfl⟩ := h
        exact Subtype.ext (cl_smul d b))) ⟨?_, ?_⟩)
  · intro a b h
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        have h' : cl f = cl g := congrArg Subtype.val h
        refine Quotient.sound' (mem_cl g f ?_)
        rw [← h']; exact mem_insert_self _ _
  · rintro ⟨c, hc⟩
    obtain ⟨q, _, rfl⟩ := mem_image.1 hc
    induction q using Quotient.inductionOn with
    | h f => exact ⟨Quotient.mk'' f, rfl⟩

/-- Atom `x.grp.actions.colourings.10.solution`. -/
theorem colourings10 :
    -- two colours
    (∀ n : ℕ, 1 ≤ n → n ≤ 5 → ∀ f : ZMod n → Fin 2,
      ∃ j : ZMod n, ∀ i, f (-i) = f (i + j)) ∧
    (¬ ∃ a : ZMod 6, ∀ i : ZMod 6,
      (show ZMod 6 → Fin 2 from ![1, 1, 0, 1, 0, 0]) (a - i)
        = (show ZMod 6 → Fin 2 from ![1, 1, 0, 1, 0, 0]) i) ∧
    -- three colours
    (∀ n : ℕ, 1 ≤ n → n ≤ 2 → ∀ f : ZMod n → Fin 3,
      ∃ j : ZMod n, ∀ i, f (-i) = f (i + j)) ∧
    (¬ ∃ a : ZMod 3, ∀ i : ZMod 3,
      (show ZMod 3 → Fin 3 from ![0, 1, 2]) (a - i) = (show ZMod 3 → Fin 3 from ![0, 1, 2]) i) ∧
    -- the counts
    Nat.card (orbitRel.Quotient (Multiplicative (ZMod 6)) (ZMod 6 → Fin 2)) = 14 ∧
    Nat.card (orbitRel.Quotient (DihedralGroup 6) (ZMod 6 → Fin 2)) = 13 ∧
    Nat.card (orbitRel.Quotient (Multiplicative (ZMod 3)) (ZMod 3 → Fin 3)) = 11 ∧
    Nat.card (orbitRel.Quotient (DihedralGroup 3) (ZMod 3 → Fin 3)) = 10 ∧
    -- the reduction to counting, for all `n` and `k`
    (∀ (n k : ℕ) [NeZero n],
      ∃ s : orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k) →
          orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k),
        Function.Involutive s ∧
        (∀ f : ZMod n → Fin k, s (Quotient.mk'' f) = Quotient.mk'' (fun x => f (-x))) ∧
        ∃ P : ℕ,
          Nat.card (orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k))
            = Nat.card (orbitRel.Quotient (DihedralGroup n) (ZMod n → Fin k)) + P ∧
          P = Nat.card {c : Set (orbitRel.Quotient (Multiplicative (ZMod n)) (ZMod n → Fin k)) //
            ∃ q, s q ≠ q ∧ c = {q, s q}}) := by
  refine ⟨?_, by decide, ?_, by decide, orbits_eq 14 (by decide +kernel),
    orbits_eq 13 (by decide +kernel), orbits_eq 11 (by decide +kernel),
    orbits_eq 10 (by decide +kernel), fun n k _ => necklaces_bracelets n k⟩
  · intro n h1 h5
    interval_cases n <;> decide +kernel
  · intro n h1 h2
    interval_cases n <;> decide +kernel

/-! ### Graphs on five vertices -/

/-- The ten edges. -/
abbrev Edge : Type := {e : Fin 5 × Fin 5 // e.1 < e.2}

def mk (a b : Fin 5) (h : a ≠ b) : Edge :=
  if h' : a < b then ⟨(a, b), h'⟩ else ⟨(b, a), lt_of_le_of_ne (not_lt.1 h') h.symm⟩

theorem mk_comm (a b : Fin 5) (h : a ≠ b) : mk a b h = mk b a h.symm := by
  unfold mk
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt_of_gt h']

instance : MulAction (Equiv.Perm (Fin 5)) Edge where
  smul g e := mk (g e.1.1) (g e.1.2) (fun h => (ne_of_lt e.2) (g.injective h))
  one_smul e := by
    change mk e.1.1 e.1.2 _ = e
    unfold mk; rw [dite_eq_left e.2]
  mul_smul a b e := by
    have key : ∀ (x y : Fin 5) (h : x ≠ y),
        mk (a (mk x y h).1.1) (a (mk x y h).1.2)
          (fun k => (ne_of_lt (mk x y h).2) (a.injective k))
          = mk (a x) (a y) (fun k => h (a.injective k)) := by
      intro x y h
      by_cases h' : x < y
      · simp only [mk, dite_eq_left h']
      · simp only [show mk x y h = ⟨(y, x), lt_of_le_of_ne (not_lt.1 h') h.symm⟩ from dite_eq_right h']
        exact mk_comm _ _ _
    exact (key _ _ _).symm

/-- The vertices and the edges of `smul` agree: `g` carries the edge `ab` to `g(a) g(b)`. -/
theorem smul_edge (g : Equiv.Perm (Fin 5)) (e : Edge) :
    g • e = mk (g e.1.1) (g e.1.2) (fun h => (ne_of_lt e.2) (g.injective h)) := rfl

/-- The graph with edges `l` (each written with the smaller vertex first). -/
def graph (l : List (Fin 5 × Fin 5)) : Edge → Fin 2 := fun e => if e.1 ∈ l then 1 else 0

set_option maxHeartbeats 4000000 in
/-- Atom `x.grp.actions.colourings.11.solution`. -/
theorem colourings11 :
    Nat.card Edge = 10 ∧ Nat.card (Equiv.Perm (Fin 5)) = 120 ∧
    -- the table: class sizes and numbers of cycles on the edges
    (∀ tc ∈ ([({1, 1, 1, 1, 1}, 1, 10), ({1, 1, 1, 2}, 10, 7), ({1, 2, 2}, 15, 6),
        ({1, 1, 3}, 20, 4), ({2, 3}, 20, 3), ({1, 4}, 30, 3), ({5}, 24, 2)]
          : List (Multiset ℕ × ℕ × ℕ)),
      (univ.filter (fun g : Equiv.Perm (Fin 5) => lens (X := Fin 5) 6 g = tc.1)).card = tc.2.1 ∧
      ∀ g : Equiv.Perm (Fin 5), lens (X := Fin 5) 6 g = tc.1 →
        Nat.card (orbitRel.Quotient (Subgroup.zpowers g) Edge) = tc.2.2) ∧
    -- (a)
    Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 5)) (Edge → Fin 2)) = 34 ∧
    -- (b), and the count for every number of edges
    (∀ m : Fin 11, Nat.card (orbitRel.Quotient (Equiv.Perm (Fin 5)) (weight Edge m))
      = ![1, 1, 2, 4, 6, 6, 6, 4, 2, 1, 1] m) ∧
    -- the graphs listed in (b): a path or two disjoint edges
    (∀ f : Edge → Fin 2, (univ.filter (fun e => f e = 1)).card = 2 →
      ∃ g : Equiv.Perm (Fin 5), g • f = graph [(0, 1), (1, 2)] ∨ g • f = graph [(0, 1), (2, 3)]) ∧
    -- a triangle, a path, a star, or a path with two edges and a disjoint edge
    (∀ f : Edge → Fin 2, (univ.filter (fun e => f e = 1)).card = 3 →
      ∃ g : Equiv.Perm (Fin 5), g • f = graph [(0, 1), (1, 2), (0, 2)]
        ∨ g • f = graph [(0, 1), (1, 2), (2, 3)] ∨ g • f = graph [(0, 1), (0, 2), (0, 3)]
        ∨ g • f = graph [(0, 1), (1, 2), (3, 4)]) := by
  have hc : ∀ (g : Equiv.Perm (Fin 5)) (x : Edge), (fun y => g • y)^[6] x ∈ cyc 6 g x := by
    decide +kernel
  have hm : (univ : Finset (Equiv.Perm (Fin 5))).val.map (fun g => lens (X := Edge) 6 g)
      = Multiset.replicate 1 {1, 1, 1, 1, 1, 1, 1, 1, 1, 1}
        + Multiset.replicate 10 {1, 1, 1, 1, 2, 2, 2} + Multiset.replicate 15 {1, 1, 2, 2, 2, 2}
        + Multiset.replicate 20 {1, 3, 3, 3} + Multiset.replicate 20 {1, 3, 6}
        + Multiset.replicate 30 {2, 4, 4} + Multiset.replicate 24 {5, 5} := by
    decide +kernel
  have hs : ∀ {M : Type} [AddCommMonoid M] (F : Multiset ℕ → M),
      ∑ g : Equiv.Perm (Fin 5), F (lens (X := Edge) 6 g)
        = F {1, 1, 1, 1, 1, 1, 1, 1, 1, 1} + 10 • F {1, 1, 1, 1, 2, 2, 2}
          + 15 • F {1, 1, 2, 2, 2, 2} + 20 • F {1, 3, 3, 3} + 20 • F {1, 3, 6}
          + 30 • F {2, 4, 4} + 24 • F {5, 5} := by
    intro M _ F
    have : ∑ g : Equiv.Perm (Fin 5), F (lens (X := Edge) 6 g)
        = (((univ : Finset (Equiv.Perm (Fin 5))).val.map
            (fun g => lens (X := Edge) 6 g)).map F).sum := by
      rw [Multiset.map_map]; rfl
    rw [this, hm]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, one_smul]
  have ncyc : ∀ g : Equiv.Perm (Fin 5),
      Nat.card (orbitRel.Quotient (Subgroup.zpowers g) Edge) = (lens (X := Edge) 6 g).card := by
    intro g
    classical
    have := Fintype.ofFinite (orbitRel.Quotient (Subgroup.zpowers g) Edge)
    have h := prod_lens 6 g (by norm_num) (hc g) (M := Multiplicative ℕ)
      (fun _ => Multiplicative.ofAdd 1)
    rw [Multiset.map_const', Multiset.prod_replicate, prod_const, card_univ] at h
    have h' := congrArg Multiplicative.toAdd h
    rw [toAdd_pow, toAdd_pow, toAdd_ofAdd, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
    rw [Nat.card_eq_fintype_card, h']
  have P : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide,
    by rw [Nat.card_eq_fintype_card, P], ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · have T : ∀ tc ∈ ([({1, 1, 1, 1, 1}, 1, 10), ({1, 1, 1, 2}, 10, 7), ({1, 2, 2}, 15, 6),
          ({1, 1, 3}, 20, 4), ({2, 3}, 20, 3), ({1, 4}, 30, 3), ({5}, 24, 2)]
            : List (Multiset ℕ × ℕ × ℕ)),
        (univ.filter (fun g : Equiv.Perm (Fin 5) => lens (X := Fin 5) 6 g = tc.1)).card = tc.2.1 ∧
        ∀ g : Equiv.Perm (Fin 5), lens (X := Fin 5) 6 g = tc.1 →
          (lens (X := Edge) 6 g).card = tc.2.2 := by
      decide +kernel
    intro tc h
    exact ⟨(T tc h).1, fun g hg => (ncyc g).trans ((T tc h).2 g hg)⟩
  · apply orbits_eq
    have e : ∀ g : Equiv.Perm (Fin 5),
        (univ.filter (fun f : Edge → Fin 2 => g • f = f)).card
          = 2 ^ (lens (X := Edge) 6 g).card := by
      intro g
      have : (univ.filter (fun f : Edge → Fin 2 => g • f = f)).card
          = Nat.card {f : Edge → Fin 2 // g • f = f} := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_of_subtype _ (fun x => by simp)).symm
      rw [this, card_fixed, ncyc, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [sum_congr rfl (fun g _ => e g), hs (fun s => 2 ^ s.card), P]
    rfl
  · intro m
    have key := orbits_weight (G := Equiv.Perm (Fin 5)) (X := Edge) 6 (by norm_num) hc
      (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4
        + 6 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 7
        + 2 * Polynomial.X ^ 8 + Polynomial.X ^ 9 + Polynomial.X ^ 10) (by
      rw [hs (fun s => (s.map (fun l => 1 + (Polynomial.X : ℕ[X]) ^ l)).prod), P]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton, nsmul_eq_mul]
      simp only [map_ofNat, Nat.cast_ofNat]
      ring) m
    rw [key]
    fin_cases m <;> simp [coeff_X, coeff_one, coeff_X_pow]

end Arche.Lessons.Sol.L3.B08
