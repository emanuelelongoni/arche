import Mathlib

/-!
Certificates for the worked solutions of Exercises 6 to 13 of the Klein four-group and elementary
abelian groups lesson.
-/

namespace Arche.Lessons.Sol.L8.B22

/-- The word space `F_2^3`. -/
abbrev V3 := Fin 3 → ZMod 2

/-- The standard basis vectors of `F_2^3`. -/
def e (i : Fin 3) : V3 := Pi.single i 1

lemma v3_add_self (v : V3) : v + v = 0 := by
  revert v; decide

/-- A subset of `F_2^3` with `0`, closed under addition, is a subgroup. -/
def ofFinset (s : Finset V3) (h0 : (0 : V3) ∈ s) (ha : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) :
    AddSubgroup V3 where
  carrier := (s : Set V3)
  zero_mem' := h0
  add_mem' := fun hx hy => ha _ hx _ hy
  neg_mem' := fun {x} hx => by
    have : -x = x := neg_eq_of_add_eq_zero_left (v3_add_self x)
    rw [this]; exact hx

/-- The subsets of `F_2^3` that are subgroups of order four. -/
def T : Finset (Finset V3) :=
  Finset.univ.powerset.filter
    (fun s => (0 : V3) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ s.card = 4)

set_option maxRecDepth 100000 in
lemma T_card : T.card = 7 := by decide

lemma seven : Nat.card {H : AddSubgroup V3 // Nat.card H = 4} = 7 := by
  classical
  have key : {H : AddSubgroup V3 // Nat.card H = 4} ≃ T :=
    { toFun := fun H => ⟨(H.1 : Set V3).toFinset, by
        simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Set.mem_toFinset, SetLike.mem_coe]
        refine ⟨H.1.zero_mem, fun x hx y hy => H.1.add_mem hx hy, ?_⟩
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        exact H.2⟩
      invFun := fun s => by
        have hs := (Finset.mem_filter.1 s.2).2
        refine ⟨ofFinset s.1 hs.1 hs.2.1, ?_⟩
        have : Nat.card (ofFinset s.1 hs.1 hs.2.1) = Nat.card s.1 := rfl
        rw [this, Nat.card_eq_fintype_card, Fintype.card_coe]
        exact hs.2.2
      left_inv := fun H => by
        apply Subtype.ext
        apply SetLike.coe_injective
        simp [ofFinset]
      right_inv := fun s => by
        apply Subtype.ext
        apply Finset.coe_injective
        rw [Set.coe_toFinset]
        rfl }
  rw [Nat.card_congr key, Nat.card_eq_fintype_card, Fintype.card_coe, T_card]

lemma coe_closure_pair (a b : V3) :
    (AddSubgroup.closure {a, b} : Set V3) = {0, a, b, a + b} := by
  have h : ∀ a b : V3, ∀ x ∈ ({0, a, b, a + b} : Finset V3), ∀ y ∈ ({0, a, b, a + b} : Finset V3),
      x + y ∈ ({0, a, b, a + b} : Finset V3) := by decide
  apply Set.Subset.antisymm
  · have hle : AddSubgroup.closure {a, b} ≤
        ofFinset {0, a, b, a + b} (by simp) (h a b) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl <;> simp [ofFinset]
    intro x hx
    simpa [ofFinset] using hle hx
  · intro x hx
    have ha : a ∈ AddSubgroup.closure ({a, b} : Set V3) := AddSubgroup.subset_closure (by simp)
    have hb : b ∈ AddSubgroup.closure ({a, b} : Set V3) := AddSubgroup.subset_closure (by simp)
    rcases hx with rfl | rfl | rfl | rfl
    · exact zero_mem _
    · exact ha
    · exact hb
    · exact add_mem ha hb

lemma card_closure_pair (a b : V3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Nat.card (AddSubgroup.closure {a, b}) = 4 := by
  have h : ∀ a b : V3, a ≠ 0 → b ≠ 0 → a ≠ b → ({0, a, b, a + b} : Finset V3).card = 4 := by
    decide
  have h2 : (AddSubgroup.closure {a, b} : Set V3) = (({0, a, b, a + b} : Finset V3) : Set V3) := by
    rw [coe_closure_pair]; simp
  calc Nat.card (AddSubgroup.closure {a, b})
      = Nat.card (({0, a, b, a + b} : Finset V3) : Set V3) := by rw [← h2]; rfl
    _ = 4 := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact h a b ha hb hab

/-- x.grp.zoo.klein-four-and-elementary-abelian.06.solution -/
theorem ex06 :
    -- step (1)
    (∀ H : AddSubgroup V3, ∃ W : Submodule (ZMod 2) V3, W.toAddSubgroup = H ∧
      (Nat.card H = 4 ↔ Module.finrank (ZMod 2) W = 2)) ∧
    -- step (2)
    (∀ W : Submodule (ZMod 2) V3, Module.finrank (ZMod 2) W = 2 →
      Nonempty (Module.Basis (Fin 2) (ZMod 2) W)) ∧
    -- step (3) is false
    (let H := AddSubgroup.closure ({e 0 + e 1, e 1 + e 2} : Set V3);
      (H : Set V3) = {0, e 0 + e 1, e 1 + e 2, e 0 + e 2} ∧ Nat.card H = 4 ∧ ∀ i, e i ∉ H) ∧
    -- only the spans of two standard vectors have a basis of standard vectors
    (∀ H : AddSubgroup V3, Nat.card H = 4 →
      ∀ i j, i ≠ j → e i ∈ H → e j ∈ H → H = AddSubgroup.closure {e i, e j}) ∧
    -- step (4)
    (Finset.card (Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))) = 3 ∧
      (∀ s : Finset (Fin 3), s.card = 2 → Nat.card (AddSubgroup.closure (e '' s)) = 4) ∧
      ∀ s t : Finset (Fin 3), AddSubgroup.closure (e '' s) = AddSubgroup.closure (e '' t) → s = t) ∧
    -- the correct number
    Nat.card {H : AddSubgroup V3 // Nat.card H = 4} = 7 ∧
    (2 ^ 3 - 1) * (2 ^ 3 - 2) / ((2 ^ 2 - 1) * (2 ^ 2 - 2)) = 7 := by
  have hne : ∀ i j : Fin 3, i ≠ j → e i ≠ 0 ∧ e j ≠ 0 ∧ e i ≠ e j := by unfold e; decide
  have pair : ∀ i j : Fin 3, i ≠ j → Nat.card (AddSubgroup.closure {e i, e j}) = 4 :=
    fun i j h => card_closure_pair _ _ (hne i j h).1 (hne i j h).2.1 (hne i j h).2.2
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide, ?_, ?_⟩, seven, by norm_num⟩
  · intro H
    refine ⟨AddSubgroup.toZModSubmodule 2 H, rfl, ?_⟩
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := AddSubgroup.toZModSubmodule 2 H)
    rw [Nat.card_zmod] at h
    have h' : Nat.card H = Nat.card (AddSubgroup.toZModSubmodule 2 H) := rfl
    rw [h', h]
    constructor
    · intro h4
      exact Nat.pow_right_injective (le_refl 2) (show 2 ^ _ = 2 ^ 2 from h4)
    · intro h2; rw [h2]; norm_num
  · intro W hW
    exact ⟨(Module.finBasis (ZMod 2) W).reindex (finCongr hW)⟩
  · intro H
    have h1 : (H : Set V3) = {0, e 0 + e 1, e 1 + e 2, e 0 + e 2} := by
      have : e 0 + e 1 + (e 1 + e 2) = e 0 + e 2 := by unfold e; decide
      rw [coe_closure_pair, this]
    refine ⟨h1, ?_, ?_⟩
    · have h : e 0 + e 1 ≠ 0 ∧ e 1 + e 2 ≠ 0 ∧ e 0 + e 1 ≠ e 1 + e 2 := by unfold e; decide
      exact card_closure_pair _ _ h.1 h.2.1 h.2.2
    · intro i hi
      have h : ∀ i, e i ≠ 0 ∧ e i ≠ e 0 + e 1 ∧ e i ≠ e 1 + e 2 ∧ e i ≠ e 0 + e 2 := by
        unfold e; decide
      rw [← SetLike.mem_coe, h1] at hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with hi | hi | hi | hi
      · exact (h i).1 hi
      · exact (h i).2.1 hi
      · exact (h i).2.2.1 hi
      · exact (h i).2.2.2 hi
  · intro H hH i j hij hi hj
    have hle : AddSubgroup.closure {e i, e j} ≤ H := by
      rw [AddSubgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      exacts [hi, hj]
    exact (AddSubgroup.eq_of_le_of_card_ge hle (by rw [hH, pair i j hij])).symm
  · intro s hs
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
    rw [Finset.coe_pair, Set.image_pair]
    exact pair i j hij
  · have key : ∀ (s : Finset (Fin 3)) (k : Fin 3), e k ∈ AddSubgroup.closure (e '' s) ↔ k ∈ s := by
      intro s k
      constructor
      · intro h
        by_contra hk
        have : ∀ v ∈ AddSubgroup.closure (e '' s), v k = 0 := by
          intro v hv
          induction hv using AddSubgroup.closure_induction with
          | mem x hx =>
            obtain ⟨i, hi, rfl⟩ := hx
            have : k ≠ i := fun h => hk (h ▸ hi)
            simp [e, this]
          | zero => rfl
          | add x y _ _ hx hy => simp [hx, hy]
          | neg x _ hx => simp [hx]
        have := this _ h
        simp [e] at this
      · intro hk
        exact AddSubgroup.subset_closure ⟨k, hk, rfl⟩
    intro s t h
    ext k
    rw [← key s k, ← key t k, h]

/-- x.grp.zoo.klein-four-and-elementary-abelian.07.solution -/
theorem ex07 {G : Type*} [Group G] (H L : Subgroup G) (hG : ∀ g : G, g ∈ H ∨ g ∈ L) :
    H = ⊤ ∨ L = ⊤ := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hH, hL⟩ := hc
  have e1 : ∃ h ∈ H, h ∉ L := by
    by_contra h
    push Not at h
    apply hL
    rw [Subgroup.eq_top_iff']
    intro g
    rcases hG g with hg | hg
    exacts [h g hg, hg]
  have e2 : ∃ l ∈ L, l ∉ H := by
    by_contra h
    push Not at h
    apply hH
    rw [Subgroup.eq_top_iff']
    intro g
    rcases hG g with hg | hg
    exacts [hg, h g hg]
  obtain ⟨h, hh, hhL⟩ := e1
  obtain ⟨l, hl, hlH⟩ := e2
  rcases hG (h * l) with p | p
  · apply hlH
    have : l = h⁻¹ * (h * l) := by group
    rw [this]; exact H.mul_mem (H.inv_mem hh) p
  · apply hhL
    have : h = (h * l) * l⁻¹ := by group
    rw [this]; exact L.mul_mem p (L.inv_mem hl)

/-- x.grp.zoo.klein-four-and-elementary-abelian.08.solution -/
theorem ex08 (p n : ℕ) [Fact p.Prime] (f : (Fin n → ZMod p) ≃+ (Fin n → ZMod p)) :
    (∀ (m : ℕ) (v : Fin n → ZMod p), f (m • v) = m • f v) ∧
    (∀ (c : ZMod p) (v : Fin n → ZMod p), f (c • v) = c • f v) ∧
    ∃ g : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p), ⇑g = ⇑f := by
  have h3 : ∀ (m : ℕ) (v : Fin n → ZMod p), f (m • v) = m • f v := by
    intro m v
    induction m with
    | zero => rw [zero_smul, zero_smul, map_zero]
    | succ m ih => rw [succ_nsmul, succ_nsmul, map_add, ih]
  have h4 : ∀ (c : ZMod p) (v : Fin n → ZMod p), f (c • v) = c • f v := by
    intro c v
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hc : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
    rw [← hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h3]
  exact ⟨h3, h4, ⟨{ f with map_smul' := h4 }, rfl⟩⟩

/-- Automorphisms of `F_p^n` as a group are counted by the invertible matrices. -/
lemma card_addAut (p n : ℕ) [Fact p.Prime] :
    Nat.card (AddAut (Fin n → ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  let E : AddAut (Fin n → ZMod p) ≃ ((Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) :=
    { toFun := fun f =>
        { f with
          map_smul' := fun c v => ZMod.map_smul f.toAddMonoidHom c v }
      invFun := fun g => g.toAddEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have E2 : ((Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) ≃ Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
    ((Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin n → ZMod p))).symm).toEquiv
  rw [Nat.card_congr (E.trans E2), Matrix.card_GL_field, ZMod.card]

lemma card_addAut_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A ≃+ B) :
    Nat.card (AddAut A) = Nat.card (AddAut B) :=
  Nat.card_congr
    { toFun := fun g => f.symm.trans (g.trans f)
      invFun := fun g => f.trans (g.trans f.symm)
      left_inv := fun g => by ext x; simp
      right_inv := fun g => by ext x; simp }

/-- x.grp.zoo.klein-four-and-elementary-abelian.09.solution -/
theorem ex09 :
    Nat.card (AddAut (ZMod 3 × ZMod 3)) = 48 ∧
    Nat.card (AddAut (ZMod 2 × ZMod 2 × ZMod 2)) = 168 ∧
    Nat.card (AddAut (ZMod 5 × ZMod 5)) = 480 ∧
    (∃ r : AddAut V3 → Equiv.Perm {v : V3 // v ≠ 0},
      Function.Injective r ∧ (∀ f v, (r f v : V3) = f v.1) ∧ Nat.card (Set.range r) = 168 ∧
      (∀ f (x y z : {v : V3 // v ≠ 0}), (z : V3) = x.1 + y.1 →
        (r f z : V3) = (r f x : V3) + (r f y : V3))) ∧
    Nat.card {v : V3 // v ≠ 0} = 7 ∧
    Nat.card (Equiv.Perm {v : V3 // v ≠ 0}) = 5040 := by
  have h2 : Nat.card (AddAut V3) = 168 := by
    rw [card_addAut 2 3]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [card_addAut_congr (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).symm.toAddEquiv,
      card_addAut 3 2]
    decide
  · let f : (ZMod 2 × ZMod 2 × ZMod 2) ≃+ V3 :=
      { toFun := fun a => ![a.1, a.2.1, a.2.2]
        invFun := fun v => (v 0, v 1, v 2)
        left_inv := fun a => rfl
        right_inv := fun v => by funext i; fin_cases i <;> rfl
        map_add' := fun a b => by funext i; fin_cases i <;> rfl }
    rw [card_addAut_congr f, h2]
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [card_addAut_congr (LinearEquiv.finTwoArrow (ZMod 5) (ZMod 5)).symm.toAddEquiv,
      card_addAut 5 2]
    decide
  · have hz : ∀ (f : AddAut V3) (v : V3), v ≠ 0 ↔ f v ≠ 0 := fun f v =>
      (map_ne_zero_iff f f.injective).symm
    let r : AddAut V3 → Equiv.Perm {v : V3 // v ≠ 0} :=
      fun f => f.toEquiv.subtypeEquiv (hz f)
    have hr : Function.Injective r := by
      intro f g h
      refine DFunLike.ext _ _ (fun v => ?_)
      by_cases hv : v = 0
      · rw [hv, map_zero, map_zero]
      · exact congrArg Subtype.val (Equiv.congr_fun h ⟨v, hv⟩)
    refine ⟨r, hr, fun _ _ => rfl, ?_, ?_⟩
    · rw [Nat.card_range_of_injective hr, h2]
    · intro f x y z h
      show f z.1 = f x.1 + f y.1
      rw [h, map_add]
  · rw [Nat.card_eq_fintype_card]; decide
  · have h7 : Fintype.card {v : V3 // v ≠ 0} = 7 := by decide
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, h7]; rfl

/-- In an abelian group with exactly four elements `x` with `x + x = 0`, there is exactly one
subgroup isomorphic to the Klein four-group. -/
lemma unique_v4 {A : Type*} [AddCommGroup A] [Finite A]
    (h4 : Nat.card {x : A // x + x = 0} = 4)
    (hex : ∀ H : AddSubgroup A, (∀ x, x ∈ H ↔ x + x = 0) → Nonempty (H ≃+ ZMod 2 × ZMod 2)) :
    Nat.card {H : AddSubgroup A // Nonempty (H ≃+ ZMod 2 × ZMod 2)} = 1 := by
  let K : AddSubgroup A :=
    { carrier := {x | x + x = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} (ha : a + a = 0) (hb : b + b = 0) => by
        show a + b + (a + b) = 0
        rw [add_add_add_comm, ha, hb, add_zero]
      neg_mem' := fun {a} (ha : a + a = 0) => by
        show -a + -a = 0
        rw [← neg_add, ha, neg_zero] }
  have hK : Nonempty (K ≃+ ZMod 2 × ZMod 2) := hex K (fun _ => Iff.rfl)
  have uniq : ∀ H : AddSubgroup A, Nonempty (H ≃+ ZMod 2 × ZMod 2) → H = K := by
    intro H ⟨f⟩
    have hle : H ≤ K := by
      intro x hx
      show x + x = 0
      have h2 : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide
      have : (⟨x, hx⟩ : H) + ⟨x, hx⟩ = 0 := f.injective (by rw [map_add, map_zero, h2])
      exact congrArg Subtype.val this
    refine AddSubgroup.eq_of_le_of_card_ge hle ?_
    have hc : Nat.card H = 4 := by
      rw [Nat.card_congr f.toEquiv, Nat.card_prod, Nat.card_zmod]
    have hc' : Nat.card K = 4 := h4
    rw [hc, hc']
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((uniq a.1 a.2).trans (uniq b.1 b.2).symm)⟩, ⟨⟨K, hK⟩⟩⟩

/-- A group of order four in which every element is its own negative is a Klein four-group. -/
lemma v4_of {B : Type*} [AddCommGroup B] (hc : Nat.card B = 4) (h : ∀ x : B, x + x = 0) :
    Nonempty (B ≃+ ZMod 2 × ZMod 2) := by
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  let _ : Module (ZMod 2) B := AddCommGroup.zmodModule (fun x => by rw [two_nsmul, h])
  have hk := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := B)
  rw [Nat.card_zmod, hc] at hk
  have h2 : Module.finrank (ZMod 2) B = 2 :=
    (Nat.pow_right_injective (le_refl 2) (show 2 ^ 2 = 2 ^ _ from hk)).symm
  exact ⟨(LinearEquiv.ofFinrankEq B (ZMod 2 × ZMod 2)
    (by rw [h2, Module.finrank_prod, Module.finrank_self])).toAddEquiv⟩

/-- x.grp.zoo.klein-four-and-elementary-abelian.10.solution -/
theorem ex10 :
    Nat.card {H : AddSubgroup (ZMod 2 × ZMod 4) // Nonempty (H ≃+ ZMod 2 × ZMod 2)} = 1 ∧
    Nat.card {H : AddSubgroup V3 // Nonempty (H ≃+ ZMod 2 × ZMod 2)} = 7 ∧
    Nat.card {H : AddSubgroup (ZMod 4 × ZMod 4) // Nonempty (H ≃+ ZMod 2 × ZMod 2)} = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h4 : Nat.card {x : ZMod 2 × ZMod 4 // x + x = 0} = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    refine unique_v4 h4 (fun H hH => v4_of ?_ (fun x => Subtype.ext ((hH x.1).1 x.2)))
    rw [Nat.card_congr (Equiv.subtypeEquivRight hH), h4]
  · rw [← seven]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun H => ?_))
    constructor
    · intro ⟨f⟩
      rw [Nat.card_congr f.toEquiv, Nat.card_prod, Nat.card_zmod]
    · intro h
      exact v4_of h (fun x => Subtype.ext (v3_add_self x.1))
  · have h4 : Nat.card {x : ZMod 4 × ZMod 4 // x + x = 0} = 4 := by
      rw [Nat.card_eq_fintype_card]; decide
    refine unique_v4 h4 (fun H hH => v4_of ?_ (fun x => Subtype.ext ((hH x.1).1 x.2)))
    rw [Nat.card_congr (Equiv.subtypeEquivRight hH), h4]

/-- x.grp.zoo.klein-four-and-elementary-abelian.11.solution -/
theorem ex11 :
    ¬ (∀ n : ℕ, 1 ≤ n → ∃ H : AddSubgroup (Fin n → ZMod 2),
        (H : Set (Fin n → ZMod 2)) = {w | 4 ∣ hammingNorm w}) ∧
    (∀ n : ℕ, (∃ H : AddSubgroup (Fin n → ZMod 2),
        (H : Set (Fin n → ZMod 2)) = {w | 4 ∣ hammingNorm w}) ↔ n ≤ 4) := by
  have main : ∀ n : ℕ, (∃ H : AddSubgroup (Fin n → ZMod 2),
        (H : Set (Fin n → ZMod 2)) = {w | 4 ∣ hammingNorm w}) ↔ n ≤ 4 := by
    intro n
    constructor
    · intro ⟨H, hH⟩
      by_contra hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      let u : Fin (m + 5) → ZMod 2 := fun i => if i.val < 4 then 1 else 0
      let v : Fin (m + 5) → ZMod 2 := fun i => if i.val < 3 ∨ i.val = 4 then 1 else 0
      have hu : hammingNorm u = 4 := by
        have : (Finset.univ.filter fun i => u i ≠ 0) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
          ext i
          simp [u, Fin.ext_iff, -Fin.val_eq_zero_iff]
          omega
        unfold hammingNorm
        rw [this]; simp [Fin.ext_iff]
      have hv : hammingNorm v = 4 := by
        have : (Finset.univ.filter fun i => v i ≠ 0) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} := by
          ext i
          simp [v, Fin.ext_iff, -Fin.val_eq_zero_iff]
          omega
        unfold hammingNorm
        rw [this]; simp [Fin.ext_iff]
      have huv : hammingNorm (u + v) = 2 := by
        have : (Finset.univ.filter fun i => (u + v) i ≠ 0) =
            {⟨3, by omega⟩, ⟨4, by omega⟩} := by
          ext i
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, Pi.add_apply, u, v]
          split_ifs <;> simp [h11] <;> omega
        unfold hammingNorm
        rw [this]; simp [Fin.ext_iff]
      have mu : u ∈ H := by
        rw [← SetLike.mem_coe, hH]; show 4 ∣ hammingNorm u; rw [hu]
      have mv : v ∈ H := by
        rw [← SetLike.mem_coe, hH]; show 4 ∣ hammingNorm v; rw [hv]
      have := H.add_mem mu mv
      rw [← SetLike.mem_coe, hH] at this
      change 4 ∣ hammingNorm (u + v) at this
      rw [huv] at this
      omega
    · intro hn
      have neg : ∀ x : Fin n → ZMod 2, -x = x := fun x => by
        funext i
        exact ZMod.neg_eq_self_mod_two _
      have closed : ∀ a b : Fin n → ZMod 2, 4 ∣ hammingNorm a → 4 ∣ hammingNorm b →
          4 ∣ hammingNorm (a + b) := by
        interval_cases n <;> decide
      exact ⟨{ carrier := {w | 4 ∣ hammingNorm w}
               zero_mem' := by simp
               add_mem' := fun ha hb => closed _ _ ha hb
               neg_mem' := fun {x} hx => by rw [neg x]; exact hx }, rfl⟩
  refine ⟨fun h => ?_, main⟩
  have := (main 5).1 (h 5 (by norm_num))
  omega

/-- x.grp.zoo.klein-four-and-elementary-abelian.12.solution -/
theorem ex12 {G : Type*} [Group G] [Finite G] (h : ∀ g : G, g ≠ 1 → orderOf g = 2) :
    ∃ n : ℕ, Nonempty (G ≃* (Fin n → Multiplicative (ZMod 2))) ∧ Nat.card G = 2 ^ n := by
  have hsq : ∀ g : G, g * g = 1 := by
    intro g
    by_cases hg : g = 1
    · rw [hg, one_mul]
    · have := pow_orderOf_eq_one g
      rwa [h g hg, pow_two] at this
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (hsq g)
  have comm : ∀ a b : G, a * b = b * a := fun a b => by
    rw [← inv (a * b), mul_inv_rev, inv, inv]
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]; exact congrArg Additive.ofMul (hsq x.toMul))
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  let b := Module.finBasis (ZMod 2) (Additive G)
  refine ⟨Module.finrank (ZMod 2) (Additive G), ?_⟩
  have f : G ≃* (Fin (Module.finrank (ZMod 2) (Additive G)) → Multiplicative (ZMod 2)) :=
    (AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv).trans
      (MulEquiv.funMultiplicative _ _)
  refine ⟨⟨f⟩, ?_⟩
  rw [Nat.card_congr f.toEquiv, Nat.card_fun, Nat.card_fin]
  congr 1
  exact Nat.card_zmod 2

/-- The symmetric group on four points; the point `i` of the exercise is `i - 1` here. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- `{e, (a b), (c d), (a b)(c d)}` as a finite set. -/
def pairing (a b c d : Fin 4) : Finset S4 :=
  {1, Equiv.swap a b, Equiv.swap c d, Equiv.swap a b * Equiv.swap c d}

/-- The identity and the three double transpositions. -/
def kset : Finset S4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

def fourSets : Finset (Finset S4) := {pairing 0 1 2 3, pairing 0 2 1 3, pairing 0 3 1 2, kset}

lemma fourSets_card : fourSets.card = 4 := by decide

lemma fourSets_spec : ∀ s ∈ fourSets, (1 : S4) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) ∧
    (∀ x ∈ s, x * x = 1) ∧ s.card = 4 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma pairs_in_fourSets : ∀ a b : S4, a * a = 1 → b * b = 1 → a * b = b * a → a ≠ 1 → b ≠ 1 →
    b ≠ a → ({1, a, b, a * b} : Finset S4) ∈ fourSets ∧ ({1, a, b, a * b} : Finset S4).card = 4 := by
  decide

/-- A finite set of permutations with `1`, closed under products, is a subgroup. -/
def subgroupOf4 (s : Finset S4) (hs : s ∈ fourSets) : Subgroup S4 where
  carrier := (s : Set S4)
  one_mem' := (fourSets_spec s hs).1
  mul_mem' := fun hx hy => (fourSets_spec s hs).2.1 _ hx _ hy
  inv_mem' := fun {x} hx => by
    have : x⁻¹ = x := inv_eq_of_mul_eq_one_left ((fourSets_spec s hs).2.2.1 x hx)
    rw [this]; exact hx

lemma subgroupOf4_v4 (s : Finset S4) (hs : s ∈ fourSets) :
    Nonempty (subgroupOf4 s hs ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hsq : ∀ x : subgroupOf4 s hs, x * x = 1 := fun x =>
    Subtype.ext ((fourSets_spec s hs).2.2.1 x.1 x.2)
  have comm : ∀ x y : subgroupOf4 s hs, x * y = y * x := fun x y => by
    have inv : ∀ g : subgroupOf4 s hs, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (hsq g)
    rw [← inv (x * y), mul_inv_rev, inv, inv]
  let _ : CommGroup (subgroupOf4 s hs) :=
    { (inferInstance : Group (subgroupOf4 s hs)) with mul_comm := comm }
  have hc : Nat.card (Additive (subgroupOf4 s hs)) = 4 := by
    show Nat.card (s : Set S4) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, (fourSets_spec s hs).2.2.2]
  obtain ⟨f⟩ := v4_of hc (fun x => congrArg Additive.ofMul (hsq x.toMul))
  exact ⟨AddEquiv.toMultiplicativeRight f⟩

lemma mem_fourSets_of_v4 (H : Subgroup S4)
    (hH : Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))) :
    ∃ s ∈ fourSets, (H : Set S4) = (s : Set S4) := by
  classical
  obtain ⟨f⟩ := hH
  have hc : Nat.card H = 4 := by
    rw [Nat.card_congr f.toEquiv]
    show Nat.card (ZMod 2 × ZMod 2) = 4
    rw [Nat.card_prod, Nat.card_zmod]
  have hsq : ∀ x ∈ H, x * x = 1 := by
    intro x hx
    have h2 : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y * y = 1 := by decide
    have : (⟨x, hx⟩ : H) * ⟨x, hx⟩ = 1 := f.injective (by rw [map_mul, map_one, h2])
    exact congrArg Subtype.val this
  have comm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    intro x hx y hy
    have inv : ∀ g ∈ H, g⁻¹ = g := fun g hg => inv_eq_of_mul_eq_one_left (hsq g hg)
    rw [← inv _ (H.mul_mem hx hy), mul_inv_rev, inv x hx, inv y hy]
  have hF : (H : Set S4).toFinset.card = 4 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact hc
  have mem : ∀ x, x ∈ (H : Set S4).toFinset ↔ x ∈ H := fun x => by simp
  have h1 : ∃ a ∈ H, a ≠ 1 := by
    obtain ⟨a, ha, ha1⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {1}) (t := (H : Set S4).toFinset) (by rw [hF]; simp)
    exact ⟨a, (mem a).1 ha, by simpa using ha1⟩
  obtain ⟨a, ha, ha1⟩ := h1
  have h2 : ∃ b ∈ H, b ≠ 1 ∧ b ≠ a := by
    obtain ⟨b, hb, hb1⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {1, a}) (t := (H : Set S4).toFinset)
      (by rw [hF]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb1
    exact ⟨b, (mem b).1 hb, hb1⟩
  obtain ⟨b, hb, hb1, hba⟩ := h2
  obtain ⟨p1, p2⟩ := pairs_in_fourSets a b (hsq a ha) (hsq b hb) (comm a ha b hb) ha1 hb1 hba
  refine ⟨_, p1, ?_⟩
  have sub : ({1, a, b, a * b} : Finset S4) ⊆ (H : Set S4).toFinset := by
    intro x hx
    rw [mem]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [H.one_mem, ha, hb, H.mul_mem ha hb]
  rw [Finset.eq_of_subset_of_card_le sub (by rw [hF, p2]), Set.coe_toFinset]

/-- x.grp.zoo.klein-four-and-elementary-abelian.13.solution -/
theorem ex13 :
    (∃ H : Subgroup S4, (H : Set S4) =
        {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} ∧
      Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ ¬ H.Normal) ∧
    Nat.card {H : Subgroup S4 // Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))} = 4 ∧
    (∃ K : Subgroup S4, (K : Set S4) =
        {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
          Equiv.swap 0 3 * Equiv.swap 1 2} ∧
      Nonempty (K ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ K.Normal) ∧
    Nat.card {H : Subgroup S4 //
      Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ ¬ H.Normal} = 3 ∧
    (∃ H : Subgroup S4, (H : Set S4) =
        {1, Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2 * Equiv.swap 1 3} ∧
      Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ ¬ H.Normal) ∧
    (∃ H : Subgroup S4, (H : Set S4) =
        {1, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 0 3 * Equiv.swap 1 2} ∧
      Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ ¬ H.Normal) ∧
    (∀ H : Subgroup S4,
      (Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ ¬ H.Normal) ↔
        (H : Set S4) = {1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3} ∨
        (H : Set S4) = {1, Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2 * Equiv.swap 1 3} ∨
        (H : Set S4) = {1, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 0 3 * Equiv.swap 1 2}) := by
  have notnormal : ∀ s (hs : s ∈ fourSets), (∃ g x : S4, x ∈ s ∧ g * x * g⁻¹ ∉ s) →
      ¬ (subgroupOf4 s hs).Normal := by
    intro s hs ⟨g, x, hx, hg⟩ hn
    exact hg (hn.conj_mem x hx g)
  have m1 : pairing 0 1 2 3 ∈ fourSets := by decide
  have m2 : pairing 0 2 1 3 ∈ fourSets := by decide
  have m3 : pairing 0 3 1 2 ∈ fourSets := by decide
  have mk : kset ∈ fourSets := by decide
  have n1 := notnormal _ m1 ⟨Equiv.swap 1 2, Equiv.swap 0 1, by decide, by decide⟩
  have n2 := notnormal _ m2 ⟨Equiv.swap 1 2, Equiv.swap 0 2, by decide, by decide⟩
  have n3 := notnormal _ m3 ⟨Equiv.swap 0 1, Equiv.swap 0 3, by decide, by decide⟩
  have kn : (subgroupOf4 kset mk).Normal := by
    have h : ∀ g : S4, ∀ x ∈ kset, g * x * g⁻¹ ∈ kset := by decide
    exact ⟨fun x hx g => h g x hx⟩
  have count : ∀ (P : Subgroup S4 → Prop) (F : Finset (Finset S4)) (hF : F ⊆ fourSets),
      (∀ H, P H → Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2))) →
      (∀ s (hs : s ∈ fourSets), P (subgroupOf4 s hs) ↔ s ∈ F) →
      Nat.card {H : Subgroup S4 // P H} = F.card := by
    intro P F hF hv hP
    have key : F ≃ {H : Subgroup S4 // P H} := by
      refine Equiv.ofBijective
        (fun s => ⟨subgroupOf4 s.1 (hF s.2), (hP _ (hF s.2)).2 s.2⟩) ⟨?_, ?_⟩
      · intro s t h
        apply Subtype.ext
        apply Finset.coe_injective
        exact congrArg (fun H : {H : Subgroup S4 // P H} => (H.1 : Set S4)) h
      · intro ⟨H, hH⟩
        obtain ⟨s, hs, hsH⟩ := mem_fourSets_of_v4 H (hv H hH)
        have e : subgroupOf4 s hs = H := SetLike.coe_injective hsH.symm
        have : s ∈ F := (hP s hs).1 (e ▸ hH)
        exact ⟨⟨s, this⟩, Subtype.ext e⟩
    rw [← Nat.card_congr key, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨⟨subgroupOf4 _ m1, ?_, subgroupOf4_v4 _ m1, n1⟩, ?_,
    ⟨subgroupOf4 _ mk, ?_, subgroupOf4_v4 _ mk, kn⟩, ?_,
    ⟨subgroupOf4 _ m2, ?c2, subgroupOf4_v4 _ m2, n2⟩,
    ⟨subgroupOf4 _ m3, ?c3, subgroupOf4_v4 _ m3, n3⟩, ?all⟩
  case c2 => simp [subgroupOf4, pairing]
  case c3 => simp [subgroupOf4, pairing]
  case all =>
    have c : ∀ s (hs : s ∈ fourSets) (a b c d : Fin 4), s = pairing a b c d →
        (subgroupOf4 s hs : Set S4) =
          {1, Equiv.swap a b, Equiv.swap c d, Equiv.swap a b * Equiv.swap c d} := by
      rintro s hs a b c d rfl
      simp [subgroupOf4, pairing]
    intro H
    constructor
    · rintro ⟨hv, hn⟩
      obtain ⟨s, hs, hsH⟩ := mem_fourSets_of_v4 H hv
      have e : subgroupOf4 s hs = H := SetLike.coe_injective hsH.symm
      subst e
      have := hs
      simp only [fourSets, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h | h
      · exact Or.inl (c s hs _ _ _ _ h)
      · exact Or.inr (Or.inl (c s hs _ _ _ _ h))
      · exact Or.inr (Or.inr (c s hs _ _ _ _ h))
      · subst h
        exact absurd kn hn
    · have go : ∀ s (hs : s ∈ fourSets) (a b c' d : Fin 4), s = pairing a b c' d →
          ¬ (subgroupOf4 s hs).Normal →
          (H : Set S4) = {1, Equiv.swap a b, Equiv.swap c' d,
            Equiv.swap a b * Equiv.swap c' d} →
          Nonempty (H ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧ ¬ H.Normal := by
        intro s hs a b c' d h hn hH
        have e : subgroupOf4 s hs = H :=
          SetLike.coe_injective ((c s hs _ _ _ _ h).trans hH.symm)
        subst e
        exact ⟨subgroupOf4_v4 s hs, hn⟩
      rintro (h | h | h)
      · exact go _ m1 _ _ _ _ rfl n1 h
      · exact go _ m2 _ _ _ _ rfl n2 h
      · exact go _ m3 _ _ _ _ rfl n3 h
  · simp [subgroupOf4, pairing]
  · refine Eq.trans ?_ fourSets_card
    exact count _ fourSets (Finset.Subset.refl _) (fun _ h => h)
      (fun s hs => ⟨fun _ => hs, fun _ => subgroupOf4_v4 s hs⟩)
  · simp [subgroupOf4, kset]
  · have h3 : (fourSets.erase kset).card = 3 := by decide
    refine Eq.trans ?_ h3
    refine count _ _ (Finset.erase_subset _ _) (fun _ h => h.1) (fun s hs => ?_)
    rw [Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun e => ?_, hs⟩
      subst e
      exact h.2 kn
    · intro h
      refine ⟨subgroupOf4_v4 s hs, ?_⟩
      have := hs
      simp only [fourSets, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [n1, n2, n3, absurd rfl h.1]

end Arche.Lessons.Sol.L8.B22
