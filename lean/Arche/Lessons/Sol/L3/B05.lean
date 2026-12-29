import Mathlib

/-!
Certificates for worked solutions of the exercises on the class equation
(`x.grp.actions.class-equation`, numbers 04 to 08 and 10 to 12).
-/

namespace Arche.Lessons.Sol.L3.B05

open Equiv Equiv.Perm Subgroup

/-! ## Common lemmas -/

section Common
variable {G : Type*} [Group G]

/-- The conjugacy class of `x` as an image of the group. -/
theorem cls_eq_image [Fintype G] [DecidableEq G] (x : G) :
    {y | IsConj x y} = ↑(Finset.univ.image (fun c : G => c * x * c⁻¹)) := by
  ext y; simp [isConj_iff]

theorem cls_ncard [Fintype G] [DecidableEq G] (x : G) :
    {y | IsConj x y}.ncard = (Finset.univ.image (fun c : G => c * x * c⁻¹)).card := by
  rw [cls_eq_image, Set.ncard_coe_finset]

theorem cent_card [Fintype G] [DecidableEq G] (x : G) :
    Nat.card (centralizer {x}) = (Finset.univ.filter (fun c : G => x * c = c * x)).card := by
  have h : (centralizer {x} : Set G) = ↑(Finset.univ.filter (fun c : G => x * c = c * x)) := by
    ext c; simp [mem_centralizer_iff]
  rw [← Nat.card_eq_finsetCard]
  exact congrArg (fun s : Set G => Nat.card s) h

/-- The size of the class of `x` is the index of its centraliser. -/
theorem cls_index (x : G) : {y | IsConj x y}.ncard = (centralizer {x}).index := by
  have h1 : MulAction.orbit (ConjAct G) x = {y | IsConj x y} := by
    ext y
    rw [ConjAct.mem_orbit_conjAct, isConj_comm]; rfl
  have h2 := MulAction.index_stabilizer (ConjAct G) x
  rw [h1] at h2
  rw [← h2, ConjAct.stabilizer_eq_centralizer]
  have h3 : centralizer ({ConjAct.toConjAct x} : Set (ConjAct G))
      = (centralizer {x}).map (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom := by
    ext c
    obtain ⟨d, rfl⟩ := ConjAct.toConjAct.surjective c
    rw [mem_map_equiv]
    simp only [mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    rfl
  rw [h3]
  exact index_map_equiv _ (ConjAct.toConjAct : G ≃* ConjAct G)

theorem cls_dvd (x : G) : {y | IsConj x y}.ncard ∣ Nat.card G := by
  rw [cls_index]; exact index_dvd_card _

theorem cls_subset_normal (N : Subgroup G) [hN : N.Normal] {x : G} (hx : x ∈ N) :
    {y | IsConj x y} ⊆ (N : Set G) := by
  intro y hy
  obtain ⟨c, rfl⟩ := isConj_iff.1 hy
  exact hN.conj_mem x hx c

theorem cls_nontrivial_iff (x : G) : {y | IsConj x y}.Nontrivial ↔ x ∉ center G := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩ hx
    have key : ∀ y, IsConj x y → y = x := by
      intro y hy
      obtain ⟨c, rfl⟩ := isConj_iff.1 hy
      rw [mem_center_iff.1 hx c, mul_inv_cancel_right]
    exact hab ((key a ha).trans (key b hb).symm)
  · intro hx
    rw [mem_center_iff] at hx
    push Not at hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨x, IsConj.refl x, g * x * g⁻¹, isConj_iff.2 ⟨g, rfl⟩, fun h => hg ?_⟩
    conv_rhs => rw [h]
    group

/-- `N` splits into its central elements and the elements in classes of more than one element. -/
theorem card_split [Finite G] (N : Subgroup G) :
    Nat.card N = Nat.card (N ⊓ center G : Subgroup G)
      + {x : G | x ∈ N ∧ {y | IsConj x y}.Nontrivial}.ncard := by
  have h1 : {x : G | x ∈ N ∧ {y | IsConj x y}.Nontrivial} = (N : Set G) \ (center G : Set G) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, cls_nontrivial_iff]
  have h2 : ((N ⊓ center G : Subgroup G) : Set G) = (N : Set G) ∩ (center G : Set G) := rfl
  have e1 : Nat.card N = (N : Set G).ncard := Nat.card_coe_set_eq (N : Set G)
  have e2 : Nat.card (N ⊓ center G : Subgroup G) = ((N ⊓ center G : Subgroup G) : Set G).ncard :=
    Nat.card_coe_set_eq _
  rw [h1, e1, e2, h2, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _)]

end Common

/-! ## Exercise 04 -/

/-- `x.grp.actions.class-equation.04.solution` -/
theorem fill_step {G : Type*} [Group G] [Finite G] {k : ℕ} (a : Fin k → G)
    (hnon : ∀ i, (ConjClasses.mk (a i)).carrier.Nontrivial)
    (hone : ∀ K : ConjClasses G, K.carrier.Nontrivial → ∃! i, ConjClasses.mk (a i) = K) :
    (∀ K : ConjClasses G, K.carrier.Nontrivial → ∃! i, ConjClasses.mk (a i) = K) ∧
    (∀ i, Nat.card (ConjClasses.mk (a i)).carrier = (centralizer {a i}).index) ∧
    (∑ᶠ K ∈ ConjClasses.noncenter G, Nat.card K.carrier) = ∑ i, (centralizer {a i}).index ∧
    Nat.card G = Nat.card (center G) + ∑ i, (centralizer {a i}).index ∧
    (∀ x g : G, centralizer {g * x * g⁻¹}
        = (centralizer {x}).map (MulAut.conj g).toMonoidHom ∧
      Nat.card (centralizer {g * x * g⁻¹}) = Nat.card (centralizer {x}) ∧
      (centralizer {g * x * g⁻¹}).index = (centralizer {x}).index) := by
  have hsize : ∀ i, Nat.card (ConjClasses.mk (a i)).carrier = (centralizer {a i}).index := by
    intro i
    have h : (ConjClasses.mk (a i)).carrier = {y | IsConj (a i) y} := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]; rfl
    rw [Nat.card_coe_set_eq, h, cls_index]
  have hinj : Function.Injective (fun i => ConjClasses.mk (a i)) := by
    intro i j h
    obtain ⟨l, _, hl⟩ := hone _ (hnon j)
    rw [hl i h, hl j rfl]
  have himg : ConjClasses.noncenter G = Set.range (fun i => ConjClasses.mk (a i)) := by
    ext K
    constructor
    · intro hK
      obtain ⟨i, hi, _⟩ := hone K hK
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact hnon i
  have hsum : (∑ᶠ K ∈ ConjClasses.noncenter G, Nat.card K.carrier)
      = ∑ i, (centralizer {a i}).index := by
    rw [himg, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl (fun i _ => hsize i)
  refine ⟨hone, hsize, hsum, ?_, ?_⟩
  · rw [← hsum]
    exact (Group.nat_card_center_add_sum_card_noncenter_eq_card G).symm
  · intro x g
    have h : centralizer {g * x * g⁻¹} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
      ext c
      rw [mem_map_equiv]
      simp only [mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, MulAut.conj_symm_apply]
      constructor
      · intro h
        have := congrArg (fun z => g⁻¹ * z * g) h
        simpa [mul_assoc] using this
      · intro h
        have := congrArg (fun z => g * z * g⁻¹) h
        simpa [mul_assoc] using this
    refine ⟨h, ?_, ?_⟩
    · rw [h]
      exact (Nat.card_congr (equivMapOfInjective (centralizer {x}) (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).toEquiv).symm
    · rw [h]; exact index_map_equiv _ (MulAut.conj g)

/-! ## Exercise 05 -/

/-- `x.grp.actions.class-equation.05.solution` -/
theorem true_false :
    (∃ g : Multiplicative (ZMod 3), g = Multiplicative.ofAdd 1 ∧ Nat.card (Multiplicative (ZMod 3)) = 3 ∧
      g ^ 3 = 1 ∧ g⁻¹ = g ^ 2 ∧ g⁻¹ ≠ g ∧ {y | IsConj g y} = {g} ∧ ¬ IsConj g g⁻¹) ∧
    (¬ ∀ (G : Type) [Group G] (x : G), IsConj x x⁻¹) ∧
    (∀ (G : Type*) [Group G] (x y : G),
      x⁻¹ * (x * y) * x = y * x ∧ IsConj (x * y) (y * x) ∧ orderOf (x * y) = orderOf (y * x)) ∧
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (σ : Perm α), IsConj σ σ⁻¹) := by
  have hne : ¬ IsConj (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
    rw [isConj_iff_eq]; decide
  refine ⟨⟨_, rfl, by simp, by decide, by decide, by decide, ?_, hne⟩, fun h => hne (h _ _), ?_, ?_⟩
  · ext y
    simp [isConj_iff_eq, eq_comm]
  · intro G _ x y
    have h : x⁻¹ * (x * y) * x = y * x := by group
    have hc : IsConj (x * y) (y * x) := isConj_iff.2 ⟨x⁻¹, by rw [inv_inv]; exact h⟩
    refine ⟨h, hc, ?_⟩
    obtain ⟨c, hc⟩ := isConj_iff.1 hc
    rw [← hc]
    exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective _).symm
  · intro α _ _ σ
    rw [isConj_iff_cycleType_eq, cycleType_inv]

/-! ## Exercise 06 -/

/-- The Klein four-group inside `S_4`. -/
def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {σ | σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3
    ∨ σ = swap 0 3 * swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

instance : DecidablePred (· ∈ V4) := fun σ =>
  inferInstanceAs (Decidable (σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨ σ = swap 0 2 * swap 1 3
    ∨ σ = swap 0 3 * swap 1 2))

def cl4 (x : Perm (Fin 4)) : Finset (Perm (Fin 4)) := Finset.univ.image (fun c => c * x * c⁻¹)

theorem normal_S4 (N : Subgroup (Perm (Fin 4))) :
    N.Normal ↔ N = ⊥ ∨ N = V4 ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤ := by
  classical
  constructor
  swap
  · rintro (rfl | rfl | rfl | rfl)
    · infer_instance
    · refine ⟨fun n hn g => ?_⟩
      have key : ∀ g : Perm (Fin 4), ∀ n : Perm (Fin 4), n ∈ V4 → g * n * g⁻¹ ∈ V4 := by
        decide +kernel
      exact key g n hn
    · infer_instance
    · infer_instance
  intro hN
  let a : Perm (Fin 4) := swap 0 1 * swap 2 3
  let b : Perm (Fin 4) := swap 0 1
  let c : Perm (Fin 4) := finRotate 4
  let d : Perm (Fin 4) := swap 0 1 * swap 1 2
  have hmem : ∀ x y : Perm (Fin 4), y ∈ cl4 x → (y ∈ N ↔ x ∈ N) := by
    intro x y hy
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hy
    constructor
    · intro h
      have := hN.conj_mem _ h g⁻¹
      simpa [mul_assoc] using this
    · intro h
      exact hN.conj_mem _ h g
  have hcover : ∀ y : Perm (Fin 4), y = 1 ∨ y ∈ cl4 a ∨ y ∈ cl4 b ∨ y ∈ cl4 c ∨ y ∈ cl4 d := by
    decide +kernel
  have hNf : Finset.univ.filter (· ∈ N) = {1} ∪ (if a ∈ N then cl4 a else ∅)
      ∪ (if b ∈ N then cl4 b else ∅) ∪ (if c ∈ N then cl4 c else ∅)
      ∪ (if d ∈ N then cl4 d else ∅) := by
    ext y
    simp only [Finset.mem_filter_univ, Finset.mem_union, Finset.mem_singleton]
    have key : ∀ x : Perm (Fin 4), y ∈ (if x ∈ N then cl4 x else ∅) ↔ (x ∈ N ∧ y ∈ cl4 x) := by
      intro x; split <;> simp [*]
    simp only [key]
    constructor
    · intro hy
      rcases hcover y with h | h | h | h | h
      · simp [h]
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(hmem _ _ h).1 hy, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨(hmem _ _ h).1 hy, h⟩))
      · exact Or.inl (Or.inr ⟨(hmem _ _ h).1 hy, h⟩)
      · exact Or.inr ⟨(hmem _ _ h).1 hy, h⟩
    · rintro ((((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · rw [h]; exact N.one_mem
      all_goals exact (hmem _ _ h2).2 h1
  have hdvd : (Finset.univ.filter (· ∈ N)).card ∣ 24 := by
    have h := N.card_subgroup_dvd_card
    have e : Nat.card N = (Finset.univ.filter (· ∈ N)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
    exact h
  rw [hNf] at hdvd
  have hN_eq : ∀ M : Subgroup (Perm (Fin 4)),
      (∀ y, y ∈ Finset.univ.filter (· ∈ N) ↔ y ∈ M) → N = M := by
    intro M h
    ext y
    simpa using h y
  by_cases ha : a ∈ N <;> by_cases hb : b ∈ N <;> by_cases hc : c ∈ N <;> by_cases hd : d ∈ N <;>
    simp only [ha, hb, hc, hd, ite_true, ite_false, Finset.union_empty] at hdvd hNf
  all_goals try (exfalso; revert hdvd; decide +kernel)
  all_goals first
    | (refine Or.inl (hN_eq _ fun y => ?_); rw [hNf, mem_bot]; revert y; decide +kernel)
    | (refine Or.inr (Or.inl (hN_eq _ fun y => ?_)); rw [hNf]; revert y; decide +kernel)
    | (refine Or.inr (Or.inr (Or.inl (hN_eq _ fun y => ?_))); rw [hNf, mem_alternatingGroup];
       revert y; decide +kernel)
    | (refine Or.inr (Or.inr (Or.inr (hN_eq _ fun y => ?_))); rw [hNf]; simp only [mem_top, iff_true];
       revert y; decide +kernel)

/-- `x.grp.actions.class-equation.06.solution` -/
theorem s4 :
    let e : Perm (Fin 4) := 1
    let a : Perm (Fin 4) := swap 0 1 * swap 2 3
    let b : Perm (Fin 4) := swap 0 1
    let c : Perm (Fin 4) := finRotate 4
    let d : Perm (Fin 4) := swap 0 1 * swap 1 2
    let cl : Perm (Fin 4) → Set (Perm (Fin 4)) := fun x => {y | IsConj x y}
    (e.cycleType = 0 ∧ a.cycleType = {2, 2} ∧ b.cycleType = {2} ∧ c.cycleType = {4} ∧
      d.cycleType = {3}) ∧
    (∀ σ τ : Perm (Fin 4), IsConj σ τ ↔ σ.cycleType = τ.cycleType) ∧
    ((cl e).ncard = 1 ∧ (cl a).ncard = 3 ∧ (cl b).ncard = 6 ∧ (cl c).ncard = 6 ∧
      (cl d).ncard = 8) ∧
    (Nat.card (centralizer {e}) = 24 ∧ Nat.card (centralizer {a}) = 8 ∧
      Nat.card (centralizer {b}) = 4 ∧ Nat.card (centralizer {c}) = 4 ∧
      Nat.card (centralizer {d}) = 3) ∧
    List.Pairwise (_root_.Disjoint) [cl e, cl a, cl b, cl c, cl d] ∧
    cl e ∪ cl a ∪ cl b ∪ cl c ∪ cl d = Set.univ ∧
    Nat.card (Perm (Fin 4)) = 1 + 3 + 6 + 6 + 8 ∧
    center (Perm (Fin 4)) = ⊥ ∧
    (V4 : Set (Perm (Fin 4))) = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
      swap 0 3 * swap 1 2} ∧
    (∀ N : Subgroup (Perm (Fin 4)),
      N.Normal ↔ N = ⊥ ∨ N = V4 ∨ N = alternatingGroup (Fin 4) ∨ N = ⊤) := by
  intro e a b c d cl
  have hcl : ∀ x, cl x = ↑(cl4 x) := fun x => cls_eq_image x
  refine ⟨by decide +kernel, fun σ τ => isConj_iff_cycleType_eq, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
    normal_S4⟩
  · simp only [hcl, Set.ncard_coe_finset]; decide +kernel
  · simp only [cent_card]; decide +kernel
  · have hd : List.Pairwise (_root_.Disjoint) [cl4 e, cl4 a, cl4 b, cl4 c, cl4 d] := by decide +kernel
    have := hd.map (S := _root_.Disjoint) (fun s : Finset (Perm (Fin 4)) => (s : Set (Perm (Fin 4))))
      (fun s t h => Finset.disjoint_coe.2 h)
    simpa only [List.map_cons, List.map_nil, hcl] using this
  · simp only [hcl, ← Finset.coe_union, ← Finset.coe_univ, Finset.coe_inj]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  · rw [eq_bot_iff]
    intro x hx
    have key : ∀ x : Perm (Fin 4), (∀ g, g * x = x * g) → x = 1 := by decide +kernel
    exact key x (mem_center_iff.1 hx)

/-! ## Exercise 07 -/

section Dihedral
open DihedralGroup
variable {n : ℕ}

theorem conj_rot (k : ZMod n) (y : DihedralGroup n) :
    IsConj (r k) y ↔ y = r k ∨ y = r (-k) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with j | j
    · left; rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
    · right; rw [inv_sr, sr_mul_r, sr_mul_sr]; congr 1; ring
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨sr 0, ?_⟩
      rw [inv_sr, sr_mul_r, sr_mul_sr]; congr 1; ring

theorem conj_refl (i : ZMod n) (y : DihedralGroup n) :
    IsConj (sr i) y ↔ ∃ j : ZMod n, y = sr (i - 2 * j) := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases c with j | j
    · exact ⟨j, by rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring⟩
    · exact ⟨i - j, by rw [inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring⟩
  · rintro ⟨j, rfl⟩
    exact ⟨r j, by rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring⟩

theorem cls_rot (k : ZMod n) : {y | IsConj (r k) y} = {r k, r (-k)} := by
  ext y; exact conj_rot k y

theorem rot_index_inj [NeZero n] {a b : ℕ} (ha : 2 * a ≤ n) (hb : 2 * b ≤ n)
    (h : IsConj (r (a : ZMod n)) (r (b : ZMod n))) : a = b := by
  have hn := NeZero.pos n
  rcases (conj_rot _ _).1 h with h | h
  · have h' := congrArg ZMod.val (r.inj h)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
    exact h'.symm
  · have h' : ((b + a : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_add, r.inj h, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at h'
    rcases Nat.eq_zero_or_pos (b + a) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 h'
      omega

theorem rot_surj [NeZero n] (t : ZMod n) :
    ∃ a : ℕ, 2 * a ≤ n ∧ IsConj (r (a : ZMod n)) (r t) := by
  have ht := ZMod.val_lt t
  rcases le_or_gt (2 * t.val) n with h | h
  · exact ⟨t.val, h, by rw [ZMod.natCast_zmod_val]⟩
  · refine ⟨n - t.val, by omega, (conj_rot _ _).2 (Or.inr ?_)⟩
    rw [Nat.cast_sub ht.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

theorem rot_two [NeZero n] {a : ℕ} (ha0 : 0 < a) (ha : 2 * a < n) :
    {y | IsConj (r (a : ZMod n)) y}.ncard = 2 := by
  rw [cls_rot, Set.ncard_pair]
  intro h
  have h' : ((2 * a : ℕ) : ZMod n) = 0 := by
    rw [two_mul, Nat.cast_add]
    nth_rewrite 2 [r.inj h]
    exact add_neg_cancel _
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem rot_one (a : ZMod n) (ha : -a = a) : {y | IsConj (r a) y}.ncard = 1 := by
  rw [cls_rot, ha]; simp

theorem sr_injective : Function.Injective (sr : ZMod n → DihedralGroup n) :=
  fun _ _ h => sr.inj h

/-- Facts about `D_n` for every `n ≥ 3`. -/
theorem dihedral_basic :
    (r 1 : DihedralGroup n) ^ n = 1 ∧ (sr 0 : DihedralGroup n) ^ 2 = 1 ∧
    (sr 0 : DihedralGroup n) * r 1 * (sr 0)⁻¹ = (r 1)⁻¹ ∧
    (∀ x : DihedralGroup n, ∃ k : ZMod n, x = r k ∨ x = r k * sr 0) := by
  refine ⟨r_one_pow_n, by rw [pow_two, sr_mul_self], ?_, ?_⟩
  · rw [inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
  · rintro (k | k)
    · exact ⟨k, Or.inl rfl⟩
    · refine ⟨-k, Or.inr ?_⟩
      rw [r_mul_sr]; congr 1; ring

theorem dihedral_odd (m : ℕ) (hm : 1 ≤ m) (hn : n = 2 * m + 1) :
    (∀ k : ZMod n, {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)}) ∧
    (∀ i : ZMod n, {y : DihedralGroup n | IsConj (sr i) y} = Set.range sr) ∧
    center (DihedralGroup n) = ⊥ ∧
    Function.Bijective (Sum.elim (fun k : Fin (m + 1) => ConjClasses.mk (r ((k : ℕ) : ZMod n)))
      (fun _ : Fin 1 => ConjClasses.mk (sr (0 : ZMod n)))) ∧
    {y : DihedralGroup n | IsConj (r 0) y}.ncard = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m → {y : DihedralGroup n | IsConj (r (k : ZMod n)) y}.ncard = 2) ∧
    {y : DihedralGroup n | IsConj (sr (0 : ZMod n)) y}.ncard = n ∧
    2 * n = 1 + 2 * m + n ∧
    Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hodd : Odd n := ⟨m, hn⟩
  have h2 : (2 : ZMod n) * ((m : ZMod n) + 1) = 1 := by
    have h : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hn, ZMod.natCast_self]
    push_cast at h
    linear_combination h
  have hrefl : ∀ i : ZMod n, {y : DihedralGroup n | IsConj (sr i) y} = Set.range sr := by
    intro i
    ext y
    simp only [Set.mem_ofPred_eq, conj_refl, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(i - t) * ((m : ZMod n) + 1), ?_⟩
      congr 1
      linear_combination (i - t) * h2
  have hbij : Function.Bijective (Sum.elim
      (fun k : Fin (m + 1) => ConjClasses.mk (r ((k : ℕ) : ZMod n)))
      (fun _ : Fin 1 => ConjClasses.mk (sr (0 : ZMod n)))) := by
    have mix : ∀ a b : ZMod n, ¬ IsConj (r a) (sr b) := by
      intro a b h
      rcases (conj_rot _ _).1 h with h | h <;> cases h
    constructor
    · rintro (k | k) (l | l) h <;> simp only [Sum.elim_inl, Sum.elim_inr,
        ConjClasses.mk_eq_mk_iff_isConj] at h
      · have := rot_index_inj (n := n) (by omega) (by omega) h
        exact congrArg Sum.inl (Fin.ext this)
      · exact absurd h (mix _ _)
      · exact absurd h.symm (mix _ _)
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · intro K
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
      rcases x with t | t
      · obtain ⟨a, ha, h⟩ := rot_surj t
        exact ⟨Sum.inl ⟨a, by omega⟩, ConjClasses.mk_eq_mk_iff_isConj.2 h⟩
      · refine ⟨Sum.inr 0, ConjClasses.mk_eq_mk_iff_isConj.2 ((conj_refl _ _).2 ?_)⟩
        have : sr t ∈ {y : DihedralGroup n | IsConj (sr 0) y} := by
          rw [hrefl]; exact ⟨t, rfl⟩
        exact (conj_refl _ _).1 this
  refine ⟨cls_rot, hrefl, center_eq_bot_of_odd_ne_one hodd (by omega), hbij, rot_one 0 neg_zero,
    fun k h1 h2 => rot_two h1 (by omega), ?_, by omega, ?_⟩
  · rw [hrefl, Set.ncard_range_of_injective sr_injective, Nat.card_zmod]
  · exact card_conjClasses_odd hodd

theorem dihedral_even (m : ℕ) (hm : 2 ≤ m) (hn : n = 2 * m) :
    (∀ k : ZMod n, {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)}) ∧
    {y : DihedralGroup n | IsConj (sr (0 : ZMod n)) y}
      = Set.range (fun j : ZMod n => r (2 * j) * sr 0) ∧
    {y : DihedralGroup n | IsConj (r 1 * sr (0 : ZMod n)) y}
      = Set.range (fun j : ZMod n => r (2 * j + 1) * sr 0) ∧
    Disjoint {y : DihedralGroup n | IsConj (sr 0) y} {y | IsConj (r 1 * sr 0) y} ∧
    {y : DihedralGroup n | IsConj (sr 0) y} ∪ {y | IsConj (r 1 * sr 0) y} = Set.range sr ∧
    (center (DihedralGroup n) : Set (DihedralGroup n)) = {1, r (m : ZMod n)} ∧
    r (m : ZMod n) ≠ (1 : DihedralGroup n) ∧
    Function.Bijective (Sum.elim (fun k : Fin (m + 1) => ConjClasses.mk (r ((k : ℕ) : ZMod n)))
      (fun b : Fin 2 => ConjClasses.mk (r ((b : ℕ) : ZMod n) * sr (0 : ZMod n)))) ∧
    {y : DihedralGroup n | IsConj (r 0) y}.ncard = 1 ∧
    {y : DihedralGroup n | IsConj (r (m : ZMod n)) y}.ncard = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → {y : DihedralGroup n | IsConj (r (k : ZMod n)) y}.ncard = 2) ∧
    {y : DihedralGroup n | IsConj (sr 0) y}.ncard = m ∧
    {y : DihedralGroup n | IsConj (r 1 * sr 0) y}.ncard = m ∧
    2 * n = 1 + 1 + 2 * (m - 1) + m + m ∧
    Nat.card (ConjClasses (DihedralGroup n)) = m + 3 ∧ m + 3 = (n + 6) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have h2n : 2 ∣ n := ⟨m, hn⟩
  let par : ZMod n →+* ZMod 2 := ZMod.castHom h2n (ZMod 2)
  have htwo : par 2 = 0 := by rw [map_ofNat]; rfl
  have hpar : ∀ t : ZMod n, par t = 0 → ∃ q : ZMod n, t = 2 * q := by
    intro t ht
    have h : ((t.val : ℕ) : ZMod 2) = 0 := by
      rw [← map_natCast par, ZMod.natCast_zmod_val]; exact ht
    rw [ZMod.natCast_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← ZMod.natCast_zmod_val t, hq]; push_cast; ring⟩
  have hrefl : ∀ i t : ZMod n, IsConj (sr i) (sr t) ↔ par t = par i := by
    intro i t
    rw [conj_refl]
    constructor
    · rintro ⟨j, h⟩
      rw [sr.inj h, map_sub, map_mul, htwo, zero_mul, sub_zero]
    · intro h
      obtain ⟨q, hq⟩ := hpar (i - t) (by rw [map_sub, h, sub_self])
      exact ⟨q, by rw [← hq, sub_sub_cancel]⟩
  have mix : ∀ a b : ZMod n, ¬ IsConj (r a) (sr b) := by
    intro a b h
    rcases (conj_rot _ _).1 h with h | h <;> cases h
  have hrs : ∀ a : ZMod n, r a * sr 0 = (sr (-a) : DihedralGroup n) := by
    intro a; rw [r_mul_sr, zero_sub]
  have hnegpar : ∀ z : ZMod 2, -z = z := by decide
  have hset : ∀ i : ZMod n, {y : DihedralGroup n | IsConj (sr i) y} = sr '' {t | par t = par i} := by
    intro i
    ext y
    constructor
    · intro h
      obtain ⟨j, rfl⟩ := (conj_refl _ _).1 h
      exact ⟨_, (hrefl _ _).1 h, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact (hrefl _ _).2 ht
  have hcl0 : {y : DihedralGroup n | IsConj (sr (0 : ZMod n)) y}
      = Set.range (fun j : ZMod n => r (2 * j) * sr 0) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range, hrs, conj_refl]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, by rw [zero_sub]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, by rw [zero_sub]⟩
  have hcl1 : {y : DihedralGroup n | IsConj (r 1 * sr (0 : ZMod n)) y}
      = Set.range (fun j : ZMod n => r (2 * j + 1) * sr 0) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range, hrs, conj_refl]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, by congr 1; ring⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, by congr 1; ring⟩
  have h01 : par 0 ≠ par (-1) := by
    rw [map_zero, map_neg, map_one]; decide
  have hdisj : Disjoint {y : DihedralGroup n | IsConj (sr 0) y} {y | IsConj (r 1 * sr 0) y} := by
    rw [hrs, hset, hset, Set.disjoint_image_iff sr_injective, Set.disjoint_left]
    intro t h0 h1
    exact h01 (h0.symm.trans h1)
  have hunion : {y : DihedralGroup n | IsConj (sr 0) y} ∪ {y | IsConj (r 1 * sr 0) y}
      = Set.range sr := by
    rw [hrs, hset, hset, ← Set.image_union, ← Set.image_univ]
    congr 1
    refine Set.eq_univ_of_forall fun t => ?_
    have key : ∀ z : ZMod 2, z = 0 ∨ z = -1 := by decide
    rcases key (par t) with h | h
    · left; rw [Set.mem_ofPred_eq, h, map_zero]
    · right; rw [Set.mem_ofPred_eq, h, map_neg, map_one]
  have hsame : {y : DihedralGroup n | IsConj (sr 0) y}.ncard
      = {y : DihedralGroup n | IsConj (r 1 * sr 0) y}.ncard := by
    rw [hrs, hset, hset, Set.ncard_image_of_injective _ sr_injective,
      Set.ncard_image_of_injective _ sr_injective]
    have : {t : ZMod n | par t = par (-1)} = (fun t => t + (-1)) '' {t | par t = par 0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_image, map_zero]
      constructor
      · intro h
        exact ⟨t + 1, by rw [map_add, h, map_neg, neg_add_cancel], by ring⟩
      · rintro ⟨u, hu, rfl⟩
        rw [map_add, hu, zero_add]
    rw [this, Set.ncard_image_of_injective _ (add_left_injective _)]
  have hsum : {y : DihedralGroup n | IsConj (sr 0) y}.ncard
      + {y : DihedralGroup n | IsConj (r 1 * sr 0) y}.ncard = n := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
      Set.ncard_range_of_injective sr_injective, Nat.card_zmod]
  have hmm : (m : ZMod n) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ← hn, ZMod.natCast_self]
  have hneg : -(m : ZMod n) = m := neg_eq_of_add_eq_zero_left hmm
  have hm0 : r (m : ZMod n) ≠ (1 : DihedralGroup n) := by
    rw [DihedralGroup.one_def]
    intro h
    have h' := r.inj h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  have hcenter : (center (DihedralGroup n) : Set (DihedralGroup n)) = {1, r (m : ZMod n)} := by
    have hz : center (DihedralGroup n) = zpowers (r (m : ZMod n)) := by
      have := center_eq_closure_of_even_ne_two (n := n) ⟨m, by omega⟩ (by omega)
      rwa [show n / 2 = m by omega] at this
    have hsq : r (m : ZMod n) * r (m : ZMod n) = (1 : DihedralGroup n) := by
      rw [r_mul_r, hmm, r_zero]
    ext x
    rw [hz]
    constructor
    · intro hx
      let H : Subgroup (DihedralGroup n) :=
        { carrier := {1, r (m : ZMod n)}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro a b (rfl | rfl) (rfl | rfl)
            · exact Or.inl (one_mul _)
            · exact Or.inr (one_mul _)
            · exact Or.inr (mul_one _)
            · exact Or.inl hsq
          inv_mem' := by
            rintro a (rfl | rfl)
            · exact Or.inl inv_one
            · exact Or.inr (inv_eq_of_mul_eq_one_left hsq) }
      have hle : zpowers (r (m : ZMod n)) ≤ H := zpowers_le.2 (Or.inr rfl)
      exact hle hx
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  have hbij : Function.Bijective (Sum.elim
      (fun k : Fin (m + 1) => ConjClasses.mk (r ((k : ℕ) : ZMod n)))
      (fun b : Fin 2 => ConjClasses.mk (r ((b : ℕ) : ZMod n) * sr (0 : ZMod n)))) := by
    have hbpar : ∀ b c : Fin 2, par (-((b : ℕ) : ZMod n)) = par (-((c : ℕ) : ZMod n)) → b = c := by
      intro b c h
      rw [map_neg, map_neg, hnegpar, hnegpar, map_natCast, map_natCast] at h
      have h' := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt b.isLt, ZMod.val_natCast_of_lt c.isLt] at h'
      exact Fin.ext h'
    constructor
    · rintro (k | b) (l | c) h <;> simp only [Sum.elim_inl, Sum.elim_inr,
        ConjClasses.mk_eq_mk_iff_isConj, hrs] at h
      · have := rot_index_inj (n := n) (by omega) (by omega) h
        exact congrArg Sum.inl (Fin.ext this)
      · exact absurd h (mix _ _)
      · exact absurd h.symm (mix _ _)
      · exact congrArg Sum.inr (hbpar _ _ ((hrefl _ _).1 h).symm)
    · intro K
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
      rcases x with t | t
      · obtain ⟨a, ha, h⟩ := rot_surj t
        exact ⟨Sum.inl ⟨a, by omega⟩, ConjClasses.mk_eq_mk_iff_isConj.2 h⟩
      · have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases key (par t) with h | h
        · refine ⟨Sum.inr 0, ConjClasses.mk_eq_mk_iff_isConj.2 ?_⟩
          rw [hrs, hrefl, h, map_neg, map_natCast]; rfl
        · refine ⟨Sum.inr 1, ConjClasses.mk_eq_mk_iff_isConj.2 ?_⟩
          rw [hrs, hrefl, h, map_neg, hnegpar, map_natCast]
          exact Nat.cast_one.symm
  have hcount : Nat.card (ConjClasses (DihedralGroup n)) = m + 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, Nat.card_fin, Nat.card_fin]
  refine ⟨cls_rot, hcl0, hcl1, hdisj, hunion, hcenter, hm0, hbij, rot_one 0 neg_zero,
    rot_one _ hneg, fun k h1 h2 => rot_two h1 (by omega), by omega, by omega, by omega, hcount,
    by omega⟩

/-- `x.grp.actions.class-equation.07.solution` -/
theorem dihedral (n : ℕ) (hn3 : 3 ≤ n) :
    (
      (r 1 : DihedralGroup n) ^ n = 1 ∧ (sr 0 : DihedralGroup n) ^ 2 = 1 ∧
      (sr 0 : DihedralGroup n) * r 1 * (sr 0)⁻¹ = (r 1)⁻¹ ∧
      (∀ x : DihedralGroup n, ∃ k : ZMod n, x = r k ∨ x = r k * sr 0)) ∧
    (∀ m : ℕ, n = 2 * m + 1 →
      (∀ k : ZMod n, {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)}) ∧
      (∀ i : ZMod n, {y : DihedralGroup n | IsConj (sr i) y} = Set.range sr) ∧
      center (DihedralGroup n) = ⊥ ∧
      Function.Bijective (Sum.elim (fun k : Fin (m + 1) => ConjClasses.mk (r ((k : ℕ) : ZMod n)))
        (fun _ : Fin 1 => ConjClasses.mk (sr (0 : ZMod n)))) ∧
      {y : DihedralGroup n | IsConj (r 0) y}.ncard = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ m → {y : DihedralGroup n | IsConj (r (k : ZMod n)) y}.ncard = 2) ∧
      {y : DihedralGroup n | IsConj (sr (0 : ZMod n)) y}.ncard = n ∧
      2 * n = 1 + 2 * m + n ∧
      Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2) ∧
    (∀ m : ℕ, n = 2 * m →
      (∀ k : ZMod n, {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)}) ∧
      {y : DihedralGroup n | IsConj (sr (0 : ZMod n)) y}
        = Set.range (fun j : ZMod n => r (2 * j) * sr 0) ∧
      {y : DihedralGroup n | IsConj (r 1 * sr (0 : ZMod n)) y}
        = Set.range (fun j : ZMod n => r (2 * j + 1) * sr 0) ∧
      Disjoint {y : DihedralGroup n | IsConj (sr 0) y} {y | IsConj (r 1 * sr 0) y} ∧
      {y : DihedralGroup n | IsConj (sr 0) y} ∪ {y | IsConj (r 1 * sr 0) y} = Set.range sr ∧
      (center (DihedralGroup n) : Set (DihedralGroup n)) = {1, r (m : ZMod n)} ∧
      r (m : ZMod n) ≠ (1 : DihedralGroup n) ∧
      Function.Bijective (Sum.elim (fun k : Fin (m + 1) => ConjClasses.mk (r ((k : ℕ) : ZMod n)))
        (fun b : Fin 2 => ConjClasses.mk (r ((b : ℕ) : ZMod n) * sr (0 : ZMod n)))) ∧
      {y : DihedralGroup n | IsConj (r 0) y}.ncard = 1 ∧
      {y : DihedralGroup n | IsConj (r (m : ZMod n)) y}.ncard = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → {y : DihedralGroup n | IsConj (r (k : ZMod n)) y}.ncard = 2) ∧
      {y : DihedralGroup n | IsConj (sr 0) y}.ncard = m ∧
      {y : DihedralGroup n | IsConj (r 1 * sr 0) y}.ncard = m ∧
      2 * n = 1 + 1 + 2 * (m - 1) + m + m ∧
      Nat.card (ConjClasses (DihedralGroup n)) = m + 3 ∧ m + 3 = (n + 6) / 2) :=
  ⟨dihedral_basic, fun m hm => dihedral_odd m (by omega) hm,
    fun m hm => dihedral_even m (by omega) hm⟩

end Dihedral

/-! ## Exercise 08 -/

/-- `x.grp.actions.class-equation.08.solution` -/
theorem order_p_sq (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (h : Nat.card G = p ^ 2)
    (a b : G) : a * b = b * a := by
  have := IsPGroup.isMulCommutative_of_card_eq_prime_sq h
  exact mul_comm' a b

/-! ## The group `S_3` and `A_3` -/

theorem a3_facts :
    let x : Perm (Fin 3) := swap 0 1 * swap 1 2
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧ x ∈ alternatingGroup (Fin 3) ∧
    {y | IsConj x y} = {x, x⁻¹} ∧ {y | IsConj x y}.ncard = 2 ∧
    {y | IsConj x y} ⊆ (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) ∧
    Nat.card (alternatingGroup (Fin 3) ⊓ center (Perm (Fin 3)) : Subgroup (Perm (Fin 3))) = 1 ∧
    ¬ alternatingGroup (Fin 3) ≤ center (Perm (Fin 3)) := by
  intro x
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hx : x ∈ alternatingGroup (Fin 3) := by
    rw [mem_alternatingGroup]; decide
  have hcl : {y | IsConj x y} = {x, x⁻¹} := by
    rw [cls_eq_image]
    have : Finset.univ.image (fun c : Perm (Fin 3) => c * x * c⁻¹) = {x, x⁻¹} := by decide +kernel
    rw [this]; simp
  have hxc : x ∉ center (Perm (Fin 3)) := by
    rw [mem_center_iff]
    intro h
    exact absurd (h (swap 0 1)) (by decide)
  have hbot : alternatingGroup (Fin 3) ⊓ center (Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨_, hy⟩
    have key : ∀ y : Perm (Fin 3), (∀ g, g * y = y * g) → y = 1 := by decide +kernel
    exact key y (mem_center_iff.1 hy)
  refine ⟨hA, hx, hcl, ?_, cls_subset_normal _ hx, ?_, fun h => hxc (h hx)⟩
  · rw [hcl, Set.ncard_pair]; decide
  · rw [hbot, card_bot]

/-! ## Exercise 10 -/

/-- `x.grp.actions.class-equation.10.solution` -/
theorem find_flaw :
    (let x : Perm (Fin 3) := swap 0 1 * swap 1 2
      let N : Subgroup (Perm (Fin 3)) := alternatingGroup (Fin 3)
      N.Normal ∧ Nat.card N = 3 ∧ {y | IsConj x y} ⊆ (N : Set (Perm (Fin 3))) ∧
      {y | IsConj x y}.ncard = 2 ∧ ¬ (2 ∣ 3) ∧ (3 : ℕ) = 1 + 2 ∧
      Nat.card (N ⊓ center (Perm (Fin 3)) : Subgroup (Perm (Fin 3))) = 1 ∧
      ¬ N ≤ center (Perm (Fin 3))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      Nat.card N = p →
      (∀ x ∈ N, {y | IsConj x y} ⊆ (N : Set G)) ∧
      (∀ x ∈ N, (∀ g : G, g * x * g⁻¹ = x) ↔ x ∈ N ⊓ center G) ∧
      (1 : G) ∈ N ⊓ center G ∧
      p = Nat.card (N ⊓ center G : Subgroup G)
        + {x : G | x ∈ N ∧ {y | IsConj x y}.Nontrivial}.ncard ∧
      ((∀ x ∈ N, {y | IsConj x y}.Nontrivial → {y | IsConj x y}.ncard = p) →
        {x : G | x ∈ N ∧ {y | IsConj x y}.Nontrivial}.ncard = 0 ∧ N ≤ center G) ∧
      (∀ x : G, {y | IsConj x y}.ncard ∣ Nat.card G) ∧
      (∀ x : G, {y | IsConj x y}.Nontrivial → (Nat.card G).minFac ≤ {y | IsConj x y}.ncard) ∧
      (p = (Nat.card G).minFac → N ≤ center G)) := by
  refine ⟨?_, ?_⟩
  · intro x N
    obtain ⟨h1, _, _, h4, h5, h6, h7⟩ := a3_facts
    exact ⟨inferInstanceAs (alternatingGroup (Fin 3)).Normal, h1, h5, h4, by decide, rfl, h6, h7⟩
  · intro G _ _ N _ p hp hN
    have hsplit := card_split N
    rw [hN] at hsplit
    have hlt : ∀ x ∈ N, {y | IsConj x y}.Nontrivial → {y | IsConj x y}.ncard < p := by
      intro x hx hnt
      have h1 : x ≠ 1 := by
        rintro rfl
        exact (cls_nontrivial_iff _).1 hnt (one_mem _)
      have hsub : {y | IsConj x y} ⊂ (N : Set G) := by
        refine ⟨cls_subset_normal N hx, fun h => ?_⟩
        have : IsConj x 1 := h N.one_mem
        exact h1 (isConj_one_left.1 this)
      have := Set.ncard_lt_ncard hsub (Set.toFinite _)
      rwa [← Nat.card_coe_set_eq (N : Set G), show Nat.card (N : Set G) = p from hN] at this
    have hmin : ∀ x : G, {y | IsConj x y}.Nontrivial →
        (Nat.card G).minFac ≤ {y | IsConj x y}.ncard := by
      intro x hnt
      have h1 := Set.one_lt_ncard_iff_nontrivial.2 hnt
      exact Nat.minFac_le_of_dvd h1 (cls_dvd x)
    have hcentral : (∀ x ∈ N, ¬ {y | IsConj x y}.Nontrivial) → N ≤ center G := by
      intro h x hx
      by_contra hc
      exact h x hx ((cls_nontrivial_iff x).2 hc)
    refine ⟨fun x hx => cls_subset_normal N hx, ?_, one_mem _, hsplit, ?_, cls_dvd, hmin, ?_⟩
    · intro x hx
      rw [mem_inf, mem_center_iff]
      simp only [hx, true_and, mul_inv_eq_iff_eq_mul]
    · intro h
      have hnone : ∀ x ∈ N, ¬ {y | IsConj x y}.Nontrivial := by
        intro x hx hnt
        exact (hlt x hx hnt).ne (h x hx hnt)
      refine ⟨?_, hcentral hnone⟩
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hnt⟩
      exact hnone x hx hnt
    · intro h
      refine hcentral fun x hx hnt => ?_
      have := hmin x hnt
      have := hlt x hx hnt
      omega

/-! ## Exercise 11 -/

/-- `x.grp.actions.class-equation.11.solution` -/
theorem order_lines :
    (∀ (p n : ℕ), p.Prime → ∀ (G : Type*) [Group G], Nat.card G = p ^ n →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ x ∈ N, {y | IsConj x y} ⊆ (N : Set G)) ∧
      (∀ x ∈ N, (∀ g : G, g * x * g⁻¹ = x) ↔ x ∈ N ⊓ center G) ∧
      Nat.card N = Nat.card (N ⊓ center G : Subgroup G)
        + {x : G | x ∈ N ∧ {y | IsConj x y}.Nontrivial}.ncard ∧
      (∀ x ∈ N, {y | IsConj x y}.Nontrivial →
        {y | IsConj x y}.ncard ∣ p ^ n ∧ p ∣ {y | IsConj x y}.ncard) ∧
      (∀ x ∈ N, {y | IsConj x y}.Nontrivial → {y | IsConj x y}.ncard ∣ Nat.card N) ∧
      p ∣ {x : G | x ∈ N ∧ {y | IsConj x y}.Nontrivial}.ncard ∧
      p ∣ Nat.card N ∧
      p ∣ Nat.card (N ⊓ center G : Subgroup G) ∧
      p ≤ Nat.card (N ⊓ center G : Subgroup G) ∧
      ∃ z ∈ N, z ∈ center G ∧ z ≠ 1) ∧
    (Nat.card (DihedralGroup 4) = 2 ^ 3 ∧ ¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    (∀ (G : Type*) [Group G] (x : G), {y | IsConj x y}.Nontrivial →
      (1 : G) ∉ {y | IsConj x y} ∧ ∀ H : Subgroup G, (H : Set G) ≠ {y | IsConj x y}) ∧
    (let x : Perm (Fin 3) := swap 0 1 * swap 1 2
      let N : Subgroup (Perm (Fin 3)) := alternatingGroup (Fin 3)
      N.Normal ∧ Nat.card N = 3 ∧ {y | IsConj x y} ⊆ (N : Set (Perm (Fin 3))) ∧
      {y | IsConj x y}.ncard = 2 ∧ ¬ ({y | IsConj x y}.ncard ∣ Nat.card N)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n hp G _ hG N _ hN
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    have hGp : IsPGroup p G := IsPGroup.of_card hG
    have hsplit := card_split N
    have hcl : ∀ x : G, {y | IsConj x y}.Nontrivial →
        {y | IsConj x y}.ncard ∣ p ^ n ∧ p ∣ {y | IsConj x y}.ncard := by
      intro x hnt
      have hd : {y | IsConj x y}.ncard ∣ p ^ n := hG ▸ cls_dvd x
      have h1 := Set.one_lt_ncard_iff_nontrivial.2 hnt
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).1 hd
      refine ⟨hd, ?_⟩
      rw [hk] at h1 ⊢
      exact dvd_pow_self p (by rintro rfl; simp at h1)
    have hpN : p ∣ Nat.card N := by
      obtain ⟨k, hk⟩ := (hGp.to_subgroup N).exists_card_eq
      rw [hk]
      refine dvd_pow_self p ?_
      rintro rfl
      exact hN (eq_bot_of_card_eq N (by simpa using hk))
    have hpZ : p ∣ Nat.card (N ⊓ center G : Subgroup G) := by
      have hP : IsPGroup p (ConjAct G) := hGp.of_equiv ConjAct.toConjAct
      have h := hP.card_modEq_card_fixedPoints N
      have e : MulAction.fixedPoints (ConjAct G) N ≃ (N ⊓ center G : Subgroup G) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, by
            refine mem_center_iff.2 fun g => ?_
            have h := congrArg Subtype.val (x.2 (ConjAct.toConjAct g))
            rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul] at h
            exact mul_inv_eq_iff_eq_mul.1 h⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun g => by
            apply Subtype.ext
            rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def]
            rw [mem_center_iff.1 z.2.2, mul_inv_cancel_right]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e] at h
      exact Nat.modEq_zero_iff_dvd.1 (h.symm.trans (Nat.modEq_zero_iff_dvd.2 hpN))
    have hle : p ≤ Nat.card (N ⊓ center G : Subgroup G) := Nat.le_of_dvd Nat.card_pos hpZ
    have hclN : ∀ x ∈ N, {y | IsConj x y}.Nontrivial → {y | IsConj x y}.ncard ∣ Nat.card N := by
      intro x hx hnt
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).1 (hcl x hnt).1
      obtain ⟨m, hm⟩ := (hGp.to_subgroup N).exists_card_eq
      have hle : {y | IsConj x y}.ncard ≤ Nat.card N :=
        Set.ncard_le_ncard (cls_subset_normal N hx) (Set.toFinite _)
      rw [hk, hm] at hle ⊢
      exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 hle)
    refine ⟨fun x hx => cls_subset_normal N hx, ?_, hsplit, fun x _ h => hcl x h, hclN, ?_, hpN,
      hpZ, hle, ?_⟩
    · intro x hx
      rw [mem_inf, mem_center_iff]
      simp only [hx, true_and, mul_inv_eq_iff_eq_mul]
    · exact (Nat.dvd_add_right hpZ).1 (hsplit ▸ hpN)
    · have : Nontrivial (N ⊓ center G : Subgroup G) :=
        Finite.one_lt_card_iff_nontrivial.1 (lt_of_lt_of_le hp.one_lt hle)
      obtain ⟨z, hz⟩ := exists_ne (1 : (N ⊓ center G : Subgroup G))
      exact ⟨z.1, z.2.1, z.2.2, fun h => hz (Subtype.ext h)⟩
  · refine ⟨by rw [DihedralGroup.nat_card]; rfl, fun h => ?_⟩
    exact absurd (h (DihedralGroup.r 1) (DihedralGroup.sr 0)) (by decide)
  · intro G _ x hnt
    have h1 : (1 : G) ∉ {y | IsConj x y} := by
      intro h
      have : x = 1 := isConj_one_left.1 h
      subst this
      exact (cls_nontrivial_iff _).1 hnt (one_mem _)
    exact ⟨h1, fun H h => h1 (h ▸ H.one_mem)⟩
  · intro x N
    obtain ⟨h1, _, _, h4, h5, _, _⟩ := a3_facts
    refine ⟨inferInstanceAs (alternatingGroup (Fin 3)).Normal, h1, h5, h4, ?_⟩
    rw [h4, h1]; decide

/-! ## Exercise 12 -/

abbrev A5 := alternatingGroup (Fin 5)

def t3 : A5 := ⟨swap 0 1 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩
def t22 : A5 := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
def t5 : A5 := ⟨finRotate 5, by rw [mem_alternatingGroup]; decide +kernel⟩

/-- `x.grp.actions.class-equation.12.solution` -/
theorem a5 :
    let cl : A5 → Set A5 := fun x => {y | IsConj x y}
    ((t3 : Perm (Fin 5)).cycleType = {3} ∧ (t22 : Perm (Fin 5)).cycleType = {2, 2} ∧
      (t5 : Perm (Fin 5)).cycleType = {5}) ∧
    (Nat.card (centralizer {(t3 : Perm (Fin 5))}) = 6 ∧
      Nat.card (centralizer {(t22 : Perm (Fin 5))}) = 8 ∧
      Nat.card (centralizer {(t5 : Perm (Fin 5))}) = 5) ∧
    (Nat.card (centralizer {t3}) = 3 ∧ Nat.card (centralizer {t22}) = 4 ∧
      Nat.card (centralizer {t5}) = 5) ∧
    ((cl 1).ncard = 1 ∧ (cl t22).ncard = 15 ∧ (cl t3).ncard = 20 ∧ (cl t5).ncard = 12 ∧
      (cl (t5 ^ 2)).ncard = 12) ∧
    List.Pairwise (_root_.Disjoint) [cl 1, cl t22, cl t3, cl t5, cl (t5 ^ 2)] ∧
    cl 1 ∪ cl t22 ∪ cl t3 ∪ cl t5 ∪ cl (t5 ^ 2) = Set.univ ∧
    cl t3 = {y : A5 | (y : Perm (Fin 5)).cycleType = {3}} ∧
    cl t22 = {y : A5 | (y : Perm (Fin 5)).cycleType = {2, 2}} ∧
    cl t5 ∪ cl (t5 ^ 2) = {y : A5 | (y : Perm (Fin 5)).cycleType = {5}} ∧
    Nat.card A5 = 1 + 15 + 20 + 12 + 12 ∧
    (∀ N : Subgroup A5, N.Normal → N = ⊥ ∨ N = ⊤) := by
  intro cl
  have hcl : ∀ x : A5, cl x = ↑(Finset.univ.image (fun c : A5 => c * x * c⁻¹)) :=
    fun x => cls_eq_image x
  have hfil : ∀ m : Multiset ℕ, {y : A5 | (y : Perm (Fin 5)).cycleType = m}
      = ↑(Finset.univ.filter (fun y : A5 => (y : Perm (Fin 5)).cycleType = m)) := by
    intro m; ext; simp
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cent_card]; decide +kernel
  · simp only [cent_card]; decide +kernel
  · simp only [hcl, Set.ncard_coe_finset]; decide +kernel
  · have hd : List.Pairwise (_root_.Disjoint) [Finset.univ.image (fun c : A5 => c * 1 * c⁻¹),
        Finset.univ.image (fun c : A5 => c * t22 * c⁻¹),
        Finset.univ.image (fun c : A5 => c * t3 * c⁻¹),
        Finset.univ.image (fun c : A5 => c * t5 * c⁻¹),
        Finset.univ.image (fun c : A5 => c * t5 ^ 2 * c⁻¹)] := by
      decide +kernel
    have := hd.map (S := _root_.Disjoint) (fun s : Finset A5 => (s : Set A5))
      (fun s t h => Finset.disjoint_coe.2 h)
    simpa only [List.map_cons, List.map_nil, hcl] using this
  · simp only [hcl, ← Finset.coe_union, ← Finset.coe_univ, Finset.coe_inj]; decide +kernel
  · rw [hcl, hfil, Finset.coe_inj]; decide +kernel
  · rw [hcl, hfil, Finset.coe_inj]; decide +kernel
  · rw [hcl, hcl, hfil, ← Finset.coe_union, Finset.coe_inj]; decide +kernel
  · rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  · intro N hN
    have := alternatingGroup.isSimpleGroup (α := Fin 5) (by rw [Nat.card_fin])
    exact hN.eq_bot_or_eq_top

end Arche.Lessons.Sol.L3.B05
