import Arche.Lessons.PGroups.ExtraspecialDecomposition
import Arche.Lessons.PGroups.ExtraspecialStandardPairs
import Arche.Lessons.PGroups.CyclicIndexModels
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# The two extraspecial groups of each order as central products of groups of order `p³`
-/

namespace Arche.Lessons.PGroups.ExtraspecialModels

open Subgroup CentralProducts ExtraspecialTools SymplecticFamilies ExtraspecialStandardPairs
open ExtraspecialDecomposition CyclicIndexModels
open scoped commutatorElement

universe u v

/-! ### Non-abelian groups of order `p³` -/

section Cubed

variable {p : ℕ} [hp : Fact p.Prime]

/-- A non-abelian group of order `p³` is extraspecial. -/
theorem extraspecial_cubed {E : Type u} [Group E] (card : Nat.card E = p ^ 3)
    (nab : ¬ ∀ a b : E, a * b = b * a) : IsExtraspecial p E := by
  have fin : Finite E := Nat.finite_of_card_ne_zero (card ▸ (pow_pos hp.out.pos 3).ne')
  have pE : IsPGroup p E := IsPGroup.of_card card
  have : Nontrivial E := by
    by_contra H
    rw [not_nontrivial_iff_subsingleton] at H
    exact nab fun a b => Subsingleton.elim _ _
  have cq := card_eq_card_quotient_mul_card_subgroup (center E)
  -- `E/Z` is not cyclic
  have ncyc : ¬ IsCyclic (E ⧸ center E) := fun _ =>
    nab (isMulCommutative_of_isCyclic_quotient_center_self E).is_comm.comm
  obtain ⟨k, hk, ck⟩ := (Nat.dvd_prime_pow hp.out).1 (card ▸ card_subgroup_dvd_card (center E))
  have cZ : Nat.card (center E) = p := by
    have nt := pE.center_nontrivial
    have k0 : k ≠ 0 := by
      rintro rfl
      exact (Finite.one_lt_card (α := center E)).ne' (by simpa using ck)
    have cq' : Nat.card (E ⧸ center E) = p ^ (3 - k) := by
      refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) ?_
      rw [← ck, ← cq, card, ck, ← pow_add]; congr 1; omega
    have k23 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases k23 with rfl | rfl | rfl
    · simpa using ck
    · exact absurd (isCyclic_of_prime_card (p := p) (by simpa using cq')) ncyc
    · have : Subsingleton (E ⧸ center E) := (Nat.card_eq_one_iff_unique.1 (by simpa using cq')).1
      exact absurd isCyclic_of_subsingleton ncyc
  have cQ : Nat.card (E ⧸ center E) = p ^ 2 := by
    rw [card, cZ, pow_succ] at cq
    exact (Nat.eq_of_mul_eq_mul_right hp.out.pos cq).symm
  have der : commutator E ≤ center E := Normal.quotient_commutative_iff_commutator_le.1
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq cQ)
  have der' : commutator E = center E := by
    refine eq_of_le_of_card_ge der ?_
    have d := card_dvd_of_le der
    rw [cZ] at d ⊢
    rcases (Nat.dvd_prime hp.out).1 d with e | e
    · refine absurd (fun a b => ?_) nab
      have := commutator_mem_commutator (mem_top a) (mem_top b)
      rw [← _root_.commutator_def, card_eq_one.1 e, mem_bot] at this
      exact commutatorElement_eq_one_iff_mul_comm.1 this
    · exact e.ge
  refine ⟨fin, pE, der', le_antisymm ?_ ?_, cZ⟩
  · refine FrattiniQuotient.frattini_le (p := p) _ (fun a => ?_) der
    by_contra H
    refine ncyc (isCyclic_of_orderOf_eq_card (a : E ⧸ center E) ?_)
    rw [cQ]
    refine orderOf_eq_prime_pow (n := 1) (fun e => H ?_) ?_
    · rw [pow_one] at e; exact (QuotientGroup.eq_one_iff (a ^ p)).1 e
    · rw [← cQ]; exact pow_card_eq_one'
  · rw [← der']; exact FrattiniQuotient.commutator_le_frattini pE

/-- `E` is a non-abelian group of order `p³` that has, for each generator `z` of its centre, a plain
pair (`s = false`) or a special pair (`s = true`). -/
structure IsModel (p : ℕ) (E : Type u) [Group E] (s : Bool) : Prop where
  ext : IsExtraspecial p E
  card : Nat.card E = p ^ 3
  std : ∀ z : E, zpowers z = center E → ∃ a b, IsPair p z a b s

theorem isModel {E : Type u} [Group E] {s : Bool} (card : Nat.card E = p ^ 3)
    (nab : ¬ ∀ a b : E, a * b = b * a)
    (H : IsExtraspecial p E → ∀ z a b : E, zpowers z = center E → z ≠ 1 → ¬ IsPair p z a b !s) :
    IsModel p E s := by
  have h := extraspecial_cubed card nab
  refine ⟨h, card, fun z hz => ?_⟩
  obtain ⟨n, hn, -, x, y, F⟩ := exists_family _ E h rfl z hz
  obtain ⟨t, a, -, b, -, P⟩ := exists_pair h hz (F.pair ⟨0, hn⟩)
  have : t = s := by
    by_contra ne
    have : t = !s := by cases s <;> cases t <;> simp_all
    exact H h z a b hz (z_ne h hz) (this ▸ P)
  exact ⟨a, b, this ▸ P⟩

end Cubed

/-! ### The four groups -/

/-- The dihedral and the quaternion group of order `8`. -/
def Two : Bool → Type
  | false => DihedralGroup 4
  | true => QuaternionGroup 2

instance : ∀ s, Group (Two s)
  | false => inferInstanceAs (Group (DihedralGroup 4))
  | true => inferInstanceAs (Group (QuaternionGroup 2))

theorem model_two (s : Bool) : IsModel 2 (Two s) s := by
  cases s
  · refine isModel (E := DihedralGroup 4) (by rw [DihedralGroup.nat_card]; norm_num) (by decide) ?_
    intro _ z a b _ hz P
    have e1 : a ^ 2 = z := P.fst.trans (pow_one z)
    have e2 : b ^ 2 = z := P.snd.trans (pow_one z)
    have key : ∀ a b : DihedralGroup 4, a * b * a⁻¹ * b⁻¹ ≠ 1 → a ^ 2 = a * b * a⁻¹ * b⁻¹ →
        b ^ 2 ≠ a * b * a⁻¹ * b⁻¹ := by decide
    have c : a * b * a⁻¹ * b⁻¹ = z := P.comm
    exact key a b (c ▸ hz) (e1.trans c.symm) (e2.trans c.symm)
  · refine isModel (E := QuaternionGroup 2)
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num) (by decide) ?_
    intro _ z a b _ hz P
    have e2 : b ^ 2 = 1 := P.snd.trans (pow_zero z)
    have key : ∀ a b : QuaternionGroup 2, a * b * a⁻¹ * b⁻¹ ≠ 1 → b ^ 2 ≠ 1 := by decide
    have c : a * b * a⁻¹ * b⁻¹ = z := P.comm
    exact key a b (c ▸ hz) e2

/-- The Heisenberg group `H_p`: the matrix with the entries `a`, `b` above the diagonal and `c` in the
corner is written `⟨a, b, c⟩`. -/
@[ext] structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

namespace Heis

variable {p : ℕ}

instance : Mul (Heis p) := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩⟩
instance : One (Heis p) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis p) := ⟨fun g => ⟨-g.a, -g.b, -g.c + g.a * g.b⟩⟩

theorem mul_def (g h : Heis p) : g * h = ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.a * h.b⟩ := rfl
theorem one_def : (1 : Heis p) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (g : Heis p) : g⁻¹ = ⟨-g.a, -g.b, -g.c + g.a * g.b⟩ := rfl

instance : Group (Heis p) where
  mul_assoc g h k := by ext <;> simp only [mul_def] <;> ring
  one_mul g := by ext <;> simp [mul_def, one_def]
  mul_one g := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel g := by ext <;> simp [mul_def, one_def, inv_def]

/-- The unitriangular matrix. -/
def toMatrix (g : Heis p) : Matrix (Fin 3) (Fin 3) (ZMod p) := !![1, g.a, g.c; 0, 1, g.b; 0, 0, 1]

/-- `H_p` is the group of the upper unitriangular `3 × 3` matrices. -/
theorem toMatrix_mul (g h : Heis p) : toMatrix (g * h) = toMatrix g * toMatrix h := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, mul_def, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals ring

theorem toMatrix_injective : Function.Injective (toMatrix (p := p)) := fun g h e => by
  ext
  · exact congrFun (congrFun e 0) 1
  · exact congrFun (congrFun e 1) 2
  · exact congrFun (congrFun e 0) 2

theorem card : Nat.card (Heis p) = p ^ 3 := by
  let e : Heis p ≃ ZMod p × ZMod p × ZMod p :=
    ⟨fun g => (g.a, g.b, g.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

theorem pow_eq (g : Heis p) (n : ℕ) :
    g ^ n = ⟨n * g.a, n * g.b, n * g.c + (n * (n - 1) / 2 : ℕ) * (g.a * g.b)⟩ := by
  induction n with
  | zero => rw [pow_zero, one_def]; simp
  | succ n ih =>
    rw [pow_succ, ih]
    refine (mul_def _ _).trans ?_
    rw [ Nat.add_sub_cancel, ClassTwoCommutators.triangle]
    ext <;> push_cast <;> ring

theorem pow_p [hp : Fact p.Prime] (odd : p ≠ 2) (g : Heis p) : g ^ p = 1 := by
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two odd
  have e : p * (p - 1) / 2 = p * m := by
    rw [Nat.mul_div_assoc _ (by omega)]; congr 1; omega
  rw [pow_eq, e]
  simp [one_def]

end Heis

section Odd

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Heisenberg group and the modular group of order `p³`. -/
def Odds : Bool → Type
  | false => Heis p
  | true => Modular p 3 le_rfl

instance : ∀ s, Group (Odds p s)
  | false => inferInstanceAs (Group (Heis p))
  | true => inferInstanceAs (Group (Modular p 3 le_rfl))

theorem model_odd (odd : p ≠ 2) (s : Bool) : IsModel p (Odds p s) s := by
  cases s
  · refine isModel (E := Heis p) Heis.card (fun H => ?_) ?_
    · have : (0 + 0 + 1 * 1 : ZMod p) = 0 + 0 + 0 * 0 := congrArg Heis.c (H ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
      simp at this
    · intro _ z a b _ hz P
      have e := P.fst
      rw [show a ^ p = 1 from Heis.pow_p odd a] at e
      simp only [datum, ite_eq_right odd, Bool.not_false, Bool.toNat_true, pow_one] at e
      exact hz e.symm
  · obtain ⟨x, y, pr⟩ : ∃ x y : Modular p 3 le_rfl,
        CyclicIndexNormalForm.IsPair p 3 x y (1 + (p : ℤ) ^ (3 - 2)) 0 :=
      ⟨_, _, CyclicIndexNormalForm.isPair_model (modular_admissible le_rfl)⟩
    have cd : Nat.card (Modular p 3 le_rfl) = p ^ 3 :=
      CyclicIndexNormalForm.card_model (by norm_num) (modular_admissible le_rfl)
    have big : ¬ p ^ (3 - 1) ≤ p := by
      have := hp.out.two_le
      norm_num
      nlinarith
    refine isModel (E := Modular p 3 le_rfl) cd (fun H => ?_) ?_
    · have a := pr.act
      rw [H y x, mul_inv_cancel_right] at a
      have : x ^ (p : ℤ) = 1 := by
        have e : x ^ (1 + (p : ℤ) ^ (3 - 2)) = x * x ^ (p : ℤ) := by rw [zpow_add, zpow_one]; norm_num
        rw [e] at a
        exact (mul_eq_left.1 a.symm)
      rw [zpow_natCast] at this
      have := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one this)
      rw [pr.order] at this
      exact big this
    · intro h z a b hz _ P
      have ea := P.fst
      have eb := P.snd
      simp only [datum, ite_eq_right odd, Bool.not_true, Bool.toNat_false, pow_zero] at ea eb
      -- the `p`-th power map is trivial on the generators `a`, `b`
      let π : Modular p 3 le_rfl →* Modular p 3 le_rfl := MonoidHom.mk' (· ^ p) (mul_pow_odd h odd)
      have top : closure {a, b} = ⊤ := by
        have := h.finite
        exact eq_top_of_card_eq _ ((card_pair h hz P.comm).trans cd.symm)
      have le : closure {a, b} ≤ π.ker := (closure_le _).2 (by
        rintro _ (rfl | rfl)
        exacts [ea, eb])
      have : x ^ p = 1 := (top ▸ le) (mem_top x)
      have := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one this)
      rw [pr.order] at this
      exact big this

end Odd

/-! ### Standard families in iterated central products -/

section Glue

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem _root_.Arche.Lessons.PGroups.ExtraspecialStandardPairs.IsPair.map {G G' : Type*} [Group G]
    [Group G'] {z a b : G} {s : Bool} (P : IsPair p z a b s) (φ : G →* G') :
    IsPair p (φ z) (φ a) (φ b) s :=
  ⟨by rw [← map_commutatorElement, P.comm], by rw [← map_pow, P.fst, map_pow],
    by rw [← map_pow, P.snd, map_pow]⟩

/-- A generator of the centre comes from a generator of the centre. -/
theorem lift_generator {Q P : Type*} [Group Q] [Group P] (φ : Q →* P) (hφ : Function.Injective φ)
    (c : (center Q).map φ = center P) {z : P} (hz : zpowers z = center P) :
    ∃ w : Q, zpowers w = center Q ∧ φ w = z := by
  obtain ⟨w, -, rfl⟩ : z ∈ (center Q).map φ := c ▸ hz ▸ mem_zpowers z
  refine ⟨w, map_injective hφ ?_, rfl⟩
  rw [c, MonoidHom.map_zpowers, hz]

variable {E : Bool → Type u} [∀ s, Group (E s)]

theorem exists_glued (mod : ∀ s, IsModel p (E s) s) {L : List Bool} {P : Type u} [Group P]
    (g : Glued E L P) : IsExtraspecial p P ∧ Nat.card P = p ^ (1 + 2 * L.length) ∧
      ∀ z : P, zpowers z = center P → ∃ x y : Fin L.length → P, IsStd p z x y L.get := by
  induction g with
  | single i P e =>
    have eP := (mod i).ext.congr e
    refine ⟨eP, by rw [← Nat.card_congr e.toEquiv, (mod i).card]; rfl, fun z hz => ?_⟩
    have c : (center (E i)).map e.toMonoidHom = center P := by
      have := map_center_range e.toMonoidHom e.injective
      rw [this, (subgroup_extraspecial eP (C := e.toMonoidHom.range) ?_ ?_).1]
      · rw [MonoidHom.range_eq_top.2 e.surjective]; exact le_top
      · rw [MonoidHom.range_eq_top.2 e.surjective]
        exact fun c _ H => mem_center_iff.2 fun d => H d (mem_top d)
    obtain ⟨w, hw, rfl⟩ := lift_generator e.toMonoidHom e.injective c hz
    obtain ⟨a, b, S⟩ := (mod i).std w hw
    have S := S.map e.toMonoidHom
    refine ⟨fun _ => e.toMonoidHom a, fun _ => e.toMonoidHom b, ⟨fun _ => S.comm,
      fun _ _ => commutatorElement_self _, fun _ _ => commutatorElement_self _, fun i j ne => ?_⟩,
      fun k => ?_⟩
    · exact absurd (Subsingleton.elim (α := Fin 1) i j) ne
    · have : [i].get k = i := by simp
      rw [this]; exact S
  | step i L Q P θ hQ e ih =>
    obtain ⟨eQ, cQ, sQ⟩ := ih
    have eE := (mod i).ext
    have := eQ.finite
    have := eE.finite
    obtain ⟨eR, cR⟩ := CentralProducts.extraspecial.2 Q (E i) eQ eE θ
    have eP := eR.congr e
    let f : Q →* P := e.toMonoidHom.comp (glue θ).left
    let g : E i →* P := e.toMonoidHom.comp (glue θ).right
    have hf : Function.Injective f := e.injective.comp (glue θ).left_injective
    have hg : Function.Injective g := e.injective.comp (glue θ).right_injective
    have comm (a b) : f a * g b = g b * f a := by
      have := congrArg e ((glue θ).commute a b)
      rwa [map_mul, map_mul] at this
    have onto (t : P) : ∃ a b, t = f a * g b := by
      obtain ⟨⟨⟨a, b⟩, h⟩⟩ : Nonempty {ab : Q × E i // ((ab : Q × E i) : (glue θ).Product) = e.symm t} :=
        let ⟨ab, h⟩ := QuotientGroup.mk_surjective (e.symm t); ⟨⟨ab, h⟩⟩
      refine ⟨a, b, ?_⟩
      have h : ((a, b) : Q × E i) = e.symm t := h
      rw [(glue θ).mk_eq] at h
      have := congrArg e h
      rw [e.apply_symm_apply, map_mul] at this
      exact this.symm
    -- the centre of `P` is the common image of the two centres
    have cenQ : (center Q).map f = center P := by
      have := eP.finite
      refine eq_of_le_of_card_ge ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        refine mem_center_iff.2 fun t => ?_
        obtain ⟨a, b, rfl⟩ := onto t
        rw [mul_assoc, ← comm, ← mul_assoc, ← map_mul, mem_center_iff.1 hc a, map_mul, mul_assoc]
      · rw [eP.card, ← eQ.card]
        exact (Nat.card_congr ((center Q).equivMapOfInjective f hf).toEquiv).le
    have cenE : (center (E i)).map g = center P := by
      have := eP.finite
      refine eq_of_le_of_card_ge ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        refine mem_center_iff.2 fun t => ?_
        obtain ⟨a, b, rfl⟩ := onto t
        rw [mul_assoc, ← map_mul, mem_center_iff.1 hc b, map_mul, ← mul_assoc, comm, mul_assoc]
      · rw [eP.card, ← eE.card]
        exact (Nat.card_congr ((center (E i)).equivMapOfInjective g hg).toEquiv).le
    refine ⟨eP, ?_, fun z hz => ?_⟩
    · rw [← Nat.card_congr e.toEquiv]
      refine cR.trans ?_
      rw [cQ, (mod i).card, ← pow_add, List.length_cons]
      refine Nat.div_eq_of_eq_mul_left hp.out.pos ?_
      rw [← pow_succ]; congr 1
    · obtain ⟨w, hw, ew⟩ := lift_generator f hf cenQ hz
      obtain ⟨w', hw', ew'⟩ := lift_generator g hg cenE hz
      obtain ⟨x, y, S⟩ := sQ w hw
      obtain ⟨a, b, S'⟩ := (mod i).std w' hw'
      have S' := S'.map g
      rw [ew'] at S'
      have F := S.fam.map f
      rw [ew] at F
      refine ⟨Fin.cons (g a) (f ∘ x), Fin.cons (g b) (f ∘ y), F.cons S'.comm
        (fun k => (comm _ _).symm) (fun k => (comm _ _).symm) (fun k => (comm _ _).symm)
        (fun k => (comm _ _).symm), fun k => ?_⟩
      cases k using Fin.cases with
      | zero => exact S'
      | succ k => exact ew ▸ (S.std k).map f

theorem glued_exists (mod : ∀ s, IsModel p (E s) s) : ∀ L : List Bool, L ≠ [] →
    ∃ (P : Type u) (_ : Group P), Glued E L P
  | [], h => absurd rfl h
  | [i], _ => ⟨E i, inferInstance, .single i _ (MulEquiv.refl _)⟩
  | i :: j :: L, _ => by
    obtain ⟨Q, _, g⟩ := glued_exists mod (j :: L) (by simp)
    have θ : center Q ≃* center (E i) :=
      mulEquivOfPrimeCardEq (p := p) (exists_glued mod g).1.card (mod i).ext.card
    exact ⟨(glue θ).Product, inferInstance, .step i _ Q _ θ g (MulEquiv.refl _)⟩

/-! ### The invariant of a list -/

omit hp in
theorem card_special : ∀ L : List Bool,
    (Finset.univ.filter fun i => L.get i = true).card = L.count true
  | [] => rfl
  | i :: L => by
    have ih := card_special L
    rw [Finset.card_filter] at ih ⊢
    rw [List.count_cons, ← ih]
    refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
    rw [add_comm]
    congr 1

omit hp in
theorem sign_get (L : List Bool) :
    Sign p L.get ↔ if p = 2 then Odd (L.count true) else true ∈ L := by
  unfold Sign
  split
  · rw [card_special]
  · rw [List.mem_iff_get]

theorem iso_of_lists (mod : ∀ s, IsModel p (E s) s) {G : Type v} [Group G] (h : IsExtraspecial p G)
    {ι : Type*} [Fintype ι] [Nonempty ι] (hG : Nat.card G = p ^ (1 + 2 * Fintype.card ι)) {z : G}
    (hz : zpowers z = center G) {x y : ι → G} {k : ι → Bool} (S : IsStd p z x y k) {L : List Bool}
    (hL : L.length = Fintype.card ι) (s : Sign p k ↔ if p = 2 then Odd (L.count true) else true ∈ L)
    {P : Type u} [Group P] (g : IsIterated E L P) : Nonempty (G ≃* P) := by
  obtain ⟨eP, cP, sP⟩ := exists_glued mod g
  obtain ⟨w, hw⟩ := exists_z eP
  obtain ⟨x', y', S'⟩ := sP w hw
  refine iso_of_sign h eP hG (by rw [cP, Fintype.card_fin]) (by simp [hL]) hz hw S S' (s.trans ?_)
  rw [sign_get, List.count_reverse, List.mem_reverse]

/-- The common form of the two cases of the theorem. -/
theorem models (mod : ∀ s, IsModel p (E s) s) :
    (∀ L : List Bool, L ≠ [] → (∃ (P : Type u) (_ : Group P), IsIterated E L P) ∧
      ∀ (P : Type u) [Group P], IsIterated E L P →
        IsExtraspecial p P ∧ Nat.card P = p ^ (1 + 2 * L.length)) ∧
    (∀ L L' : List Bool, L ≠ [] → L.length = L'.length →
      ((if p = 2 then Odd (L.count true) else true ∈ L) ↔
        if p = 2 then Odd (L'.count true) else true ∈ L') →
      ∀ (P P' : Type u) [Group P] [Group P'], IsIterated E L P → IsIterated E L' P' →
        Nonempty (P ≃* P')) ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (G : Type v) [Group G], IsExtraspecial p G →
      Nat.card G = p ^ (1 + 2 * n) →
        (∀ (P : Type u) [Group P], IsIterated E (List.replicate n false) P → Nonempty (G ≃* P)) ∨
        ∀ (P : Type u) [Group P], IsIterated E (List.replicate (n - 1) false ++ [true]) P →
          Nonempty (G ≃* P) := by
  refine ⟨fun L hL => ⟨glued_exists mod _ (by simpa using hL), fun P _ g => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, b, -⟩ := exists_glued mod g
    exact ⟨a, by rw [b, List.length_reverse]⟩
  · intro L L' hL len s P P' _ _ g g'
    obtain ⟨eP, cP, sP⟩ := exists_glued mod g
    obtain ⟨w, hw⟩ := exists_z eP
    obtain ⟨x, y, S⟩ := sP w hw
    have : Nonempty (Fin L.reverse.length) :=
      ⟨⟨0, by rw [List.length_reverse]; exact List.length_pos_iff.2 hL⟩⟩
    refine iso_of_lists mod eP (by rw [cP, Fintype.card_fin]) hw S (by simp [len]) ?_ g'
    rw [sign_get, List.count_reverse, List.mem_reverse]; exact s
  · intro n hn G _ h hG
    obtain ⟨z, hz⟩ := exists_z h
    obtain ⟨m, hm, cm, x, y, F⟩ := exists_family _ G h rfl z hz
    have mn : m = n := by
      have := Nat.pow_right_injective hp.out.two_le (cm.symm.trans hG)
      omega
    subst mn
    obtain ⟨a, b, k, S⟩ := exists_std h hz F
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    by_cases s : Sign p k
    · refine .inr fun P _ g => iso_of_lists mod h (by rw [cm, Fintype.card_fin]) hz S ?_ ?_ g
      · simp; omega
      · refine iff_of_true s ?_
        split <;> simp [List.count_append, List.count_replicate]
    · refine .inl fun P _ g => iso_of_lists mod h (by rw [cm, Fintype.card_fin]) hz S (by simp) ?_ g
      refine iff_of_false s ?_
      split <;> simp [List.count_replicate]

end Glue

/-- `grp.pgroups.extraspecial-classification.proof-identify-coincidences-among-central-products`, which
proves `grp.pgroups.extraspecial-central-product-models`. A list of truth values stands for a central
product of groups of order `p³`: for `p = 2` the entry `false` is `D₄` and `true` is `Q₈`; for odd `p`
the entry `false` is `H_p` and `true` is the modular group of order `p³`. -/
theorem identify_coincidences :
    -- `p = 2`
    ((∀ L : List Bool, L ≠ [] → (∃ (P : Type) (_ : Group P), IsIterated Two L P) ∧
        ∀ (P : Type) [Group P], IsIterated Two L P →
          IsExtraspecial 2 P ∧ Nat.card P = 2 ^ (1 + 2 * L.length)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (G : Type u) [Group G], IsExtraspecial 2 G →
        Nat.card G = 2 ^ (1 + 2 * n) →
          (∀ (P : Type) [Group P], IsIterated Two (List.replicate n false) P → Nonempty (G ≃* P)) ∨
          ∀ (P : Type) [Group P], IsIterated Two (List.replicate (n - 1) false ++ [true]) P →
            Nonempty (G ≃* P)) ∧
      ∀ L : List Bool, L ≠ [] → ∀ (P P' : Type) [Group P] [Group P'], IsIterated Two L P →
        (Even (L.count true) → IsIterated Two (List.replicate L.length false) P' →
          Nonempty (P ≃* P')) ∧
        (Odd (L.count true) → IsIterated Two (List.replicate (L.length - 1) false ++ [true]) P' →
          Nonempty (P ≃* P'))) ∧
    -- `p` odd
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (∀ L : List Bool, L ≠ [] → (∃ (P : Type) (_ : Group P), IsIterated (Odds p) L P) ∧
        ∀ (P : Type) [Group P], IsIterated (Odds p) L P →
          IsExtraspecial p P ∧ Nat.card P = p ^ (1 + 2 * L.length)) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (G : Type u) [Group G], IsExtraspecial p G →
        Nat.card G = p ^ (1 + 2 * n) →
          (∀ (P : Type) [Group P], IsIterated (Odds p) (List.replicate n false) P →
            Nonempty (G ≃* P)) ∨
          ∀ (P : Type) [Group P], IsIterated (Odds p) (List.replicate (n - 1) false ++ [true]) P →
            Nonempty (G ≃* P)) ∧
      ∀ L : List Bool, L ≠ [] → ∀ (P P' : Type) [Group P] [Group P'], IsIterated (Odds p) L P →
        (true ∉ L → IsIterated (Odds p) (List.replicate L.length false) P' → Nonempty (P ≃* P')) ∧
        (true ∈ L → IsIterated (Odds p) (List.replicate (L.length - 1) false ++ [true]) P' →
          Nonempty (P ≃* P')) := by
  have len {L : List Bool} (hL : L ≠ []) :
      L.length = (List.replicate (L.length - 1) false ++ [true]).length := by
    have := List.length_pos_iff.2 hL
    simp; omega
  constructor
  · obtain ⟨a, b, c⟩ := models.{0, u} model_two
    refine ⟨a, c, fun L hL P P' _ _ g => ⟨fun e g' => ?_, fun o g' => ?_⟩⟩
    · refine b L _ hL (by simp) ?_ P P' g g'
      simpa [List.count_replicate] using e
    · refine b L _ hL (len hL) ?_ P P' g g'
      simpa [List.count_append, List.count_replicate] using o
  · intro p _ odd
    obtain ⟨a, b, c⟩ := models.{0, u} (model_odd p odd)
    refine ⟨a, c, fun L hL P P' _ _ g => ⟨fun e g' => ?_, fun o g' => ?_⟩⟩
    · refine b L _ hL (by simp) ?_ P P' g g'
      simpa [odd] using e
    · refine b L _ hL (len hL) ?_ P P' g g'
      simpa [odd] using o

end Arche.Lessons.PGroups.ExtraspecialModels
