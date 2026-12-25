import Arche.Lessons.PGroups.SymplecticFamilies

/-!
# An extraspecial group is a central product of groups of order `p³`
-/

namespace Arche.Lessons.PGroups.ExtraspecialDecomposition

open Subgroup CentralProducts ExtraspecialTools SymplecticFamilies
open scoped commutatorElement

universe u v

/-! ### Iterated central products -/

/-- The data of a central product with the whole centres identified by `θ`. -/
def glue {Q : Type u} {E : Type v} [Group Q] [Group E] (θ : center Q ≃* center E) : Amalgam Q E :=
  ⟨center Q, center E, le_rfl, le_rfl, θ⟩

/-- `Glued E L P`: the group `P` is obtained from the groups `E i`, `i` in the list `L`, starting with
the last entry of `L` and gluing one more factor at a time along the centres, with any isomorphisms of
the centres. -/
inductive Glued {ι : Type v} (E : ι → Type u) [∀ i, Group (E i)] :
    List ι → ∀ (P : Type u) [Group P], Prop
  | single (i : ι) (P : Type u) [Group P] (e : E i ≃* P) : Glued E [i] P
  | step (i : ι) (L : List ι) (Q P : Type u) [Group Q] [Group P] (θ : center Q ≃* center (E i))
      (hQ : Glued E L Q) (e : (glue θ).Product ≃* P) : Glued E (i :: L) P

/-- `P` is an iterated central product `(⋯((E_1 ∘ E_2) ∘ E_3)⋯) ∘ E_n` of the groups `E i`, `i` in the
list `L`, from left to right, with the centres identified at each step. -/
def IsIterated {ι : Type v} (E : ι → Type u) [∀ i, Group (E i)] (L : List ι) (P : Type u) [Group P] :
    Prop := Glued E L.reverse P

/-- A group with two injective homomorphisms whose images commute, generate, and meet exactly in the
images of the centres, is a central product. -/
theorem exists_glue {Q E P : Type u} [Group Q] [Group E] [Group P] (f : Q →* P) (g : E →* P)
    (hf : Function.Injective f) (hg : Function.Injective g) (comm : ∀ a b, f a * g b = g b * f a)
    (onto : ∀ x, ∃ a b, x = f a * g b) (h1 : f.range ⊓ g.range = (center Q).map f)
    (h2 : f.range ⊓ g.range = (center E).map g) :
    ∃ θ : center Q ≃* center E, Nonempty ((glue θ).Product ≃* P) := by
  let θ : center Q ≃* center E := ((center Q).equivMapOfInjective f hf).trans
    ((MulEquiv.subgroupCongr (h1.symm.trans h2)).trans ((center E).equivMapOfInjective g hg).symm)
  have hθ (a : center Q) : g (θ a) = f a := by
    have e := ((center E).equivMapOfInjective g hg).apply_symm_apply
      (MulEquiv.subgroupCongr (h1.symm.trans h2) ((center Q).equivMapOfInjective f hf a))
    exact (coe_equivMapOfInjective_apply _ g hg _).symm.trans (congrArg Subtype.val e)
  let μ : Q × E →* P :=
    { toFun := fun x => f x.1 * g x.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        rw [mul_assoc, ← mul_assoc (f y.1), comm y.1 x.2]; simp only [mul_assoc] }
  have ker : (glue θ).D = μ.ker := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
      have hc : g (θ c) = f (c : center Q) := hθ c
      change f (c : center Q) * g (θ c : E)⁻¹ = 1
      rw [map_inv, hc, mul_inv_cancel]
    · intro e
      have e : f a * g b = 1 := e
      have ha : f a ∈ (center Q).map f := by
        rw [← h1]
        exact ⟨⟨a, rfl⟩, b⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left e).symm⟩
      have ha := (mem_map_iff_mem hf).1 ha
      refine ⟨⟨a, ha⟩, Prod.ext rfl (hg ?_)⟩
      change g b = g (θ ⟨a, ha⟩ : E)⁻¹
      rw [map_inv, hθ]; exact eq_inv_of_mul_eq_one_right e
  exact ⟨θ, ⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective μ fun x => by
      obtain ⟨a, b, rfl⟩ := onto x
      exact ⟨(a, b), rfl⟩)⟩⟩

/-! ### Part 1 -/

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- Part 1 by induction on the order. That the order is `p^(1+2n)` is not assumed. -/
theorem exists_family (N : ℕ) : ∀ (G : Type u) [Group G], IsExtraspecial p G → Nat.card G = N →
    ∀ z : G, zpowers z = center G →
      ∃ n, 1 ≤ n ∧ Nat.card G = p ^ (1 + 2 * n) ∧ ∃ x y : Fin n → G, IsFamily z x y := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ h hN z hz
  have := h.finite
  -- step 1
  obtain ⟨a, b, hab⟩ : ∃ a b : G, ⁅a, b⁆ = z := by
    obtain ⟨a, ha⟩ : ∃ a, a ∉ center G := by
      by_contra! H
      have : commutator G = ⊥ := (eq_bot_iff_forall _).2 fun x hx => by
        have : commutator G ≤ ⊥ := Subgroup.commutator_le.2 fun a _ b _ =>
          mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (H b) a))
        exact mem_bot.1 (this hx)
      have c := h.card
      rw [← h.derived, this, card_bot] at c
      exact hp.out.one_lt.ne c
    obtain ⟨b, hb⟩ : ∃ b : G, ⁅a, b⁆ ≠ 1 := by
      by_contra! H
      exact ha (mem_center_iff.2 fun b => (commutatorElement_eq_one_iff_mul_comm.1 (H b)).symm)
    obtain ⟨d, hd⟩ := exists_pw (p := p) (z_pow h hz) (hz ▸ comm_mem h a b)
    have d0 : d ≠ 0 := by
      rintro rfl
      exact hb (by rw [hd, ZMod.val_zero, pow_zero])
    refine ⟨a, b ^ (d⁻¹).val, ?_⟩
    have := ClassTwoCommutators.zpow_right (le h) a b ((d⁻¹).val : ℤ)
    rw [zpow_natCast, zpow_natCast] at this
    have one := Fact.mk hp.out.one_lt
    rw [this, hd, ← pw_mul (z_pow h hz), mul_inv_cancel₀ d0, ZMod.val_one,
      pow_one]
  -- steps 2, 3 and 4
  obtain ⟨-, -, int, inter, cC, eC, card⟩ := split h hz hab
  have cH := card_pair h hz hab
  have ha : a ∈ closure {a, b} := subset_closure (Or.inl rfl)
  have hb : b ∈ closure {a, b} := subset_closure (Or.inr rfl)
  generalize closure {a, b} = H at *
  by_cases ab : ∀ c ∈ centralizer (H : Set G), ∀ d ∈ centralizer (H : Set G), c * d = d * c
  · -- `C = Z`
    have CZ : centralizer (H : Set G) = center G := by
      refine le_antisymm (fun c hc => ?_) (center_le_centralizer _)
      rw [← cC]
      exact ⟨⟨c, hc⟩, mem_center_iff.2 fun d => Subtype.ext (ab d d.2 c hc), rfl⟩
    rw [CZ, h.card, ← pow_succ] at card
    refine ⟨1, le_rfl, card, fun _ => a, fun _ => b, fun _ => hab, fun _ _ => commutatorElement_self a,
      fun _ _ => commutatorElement_self b, fun i j h => absurd (Subsingleton.elim i j) h⟩
  · -- step 5
    have eC := eC ab
    have zC : z ∈ centralizer (H : Set G) := center_le_centralizer _ (hz ▸ mem_zpowers z)
    have hz' : zpowers (⟨z, zC⟩ : centralizer (H : Set G)) = center _ := by
      apply map_injective (centralizer (H : Set G)).subtype_injective
      rw [cC, MonoidHom.map_zpowers]; exact hz
    have lt : Nat.card (centralizer (H : Set G)) < N := by
      rw [← hN, card]
      have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.out.one_lt
      nlinarith [Nat.card_pos (α := centralizer (H : Set G))]
    obtain ⟨m, hm, cm, x, y, F⟩ := ih _ lt _ eC rfl _ hz'
    refine ⟨m + 1, by omega, by rw [card, cm, ← pow_add]; congr 1; ring, _, _,
      (F.map (centralizer (H : Set G)).subtype).cons hab ?_ ?_ ?_ ?_⟩
    exacts [fun i => int.comm a ha _ (x i).2, fun i => int.comm a ha _ (y i).2,
      fun i => int.comm b hb _ (x i).2, fun i => int.comm b hb _ (y i).2]

/-! ### Part 2 -/

/-- Products taken factor by factor, if the entries at different places commute. -/
theorem prod_mul_prod {G : Type*} [Group G] : ∀ (n : ℕ) (a b : Fin n → G),
    (∀ i j, i ≠ j → a i * b j = b j * a i) →
      (List.ofFn a).prod * (List.ofFn b).prod = (List.ofFn (a * b)).prod
  | 0, _, _, _ => by simp
  | n + 1, a, b, H => by
    have ih := prod_mul_prod n (fun i => a i.succ) (fun i => b i.succ)
      fun i j h => H _ _ fun e => h (Fin.succ_injective _ e)
    have c : Commute (List.ofFn fun i => a i.succ).prod (b 0) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact H _ _ (Fin.succ_ne_zero i)
    simp only [List.ofFn_succ, List.prod_cons, Pi.mul_apply]
    rw [mul_assoc, ← mul_assoc _ (b 0), c.eq, mul_assoc (b 0), ih]
    simp only [mul_assoc]; rfl

theorem prod_single {G : Type*} [Group G] : ∀ (n : ℕ) (i : Fin n) (g : G),
    (List.ofFn (Pi.mulSingle i g : Fin n → G)).prod = g
  | n + 1, i, g => by
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have : (fun j : Fin n => (Pi.mulSingle 0 g : Fin (n + 1) → G) j.succ) = fun _ => 1 := by
        ext j; exact Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero j) g
      rw [this]; simp
    | succ i =>
      have : (fun j : Fin n => (Pi.mulSingle i.succ g : Fin (n + 1) → G) j.succ) =
          Pi.mulSingle i g := by
        ext j
        by_cases e : j = i
        · subst e; simp
        · rw [Pi.mulSingle_eq_of_ne e, Pi.mulSingle_eq_of_ne fun h => e (Fin.succ_injective _ h)]
      rw [this, prod_single n i g, Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero i).symm, one_mul]

/-- If the subgroups `H_1, …, H_n` commute elementwise and generate `G`, then `G = H_1 ⋯ H_n`. -/
theorem eq_prod {G : Type*} [Group G] {n : ℕ} (H : Fin n → Subgroup G) (top : ⨆ i, H i = ⊤)
    (comm : ∀ i j, i ≠ j → ∀ a ∈ H i, ∀ b ∈ H j, a * b = b * a) (g : G) :
    ∃ a : Fin n → G, (∀ i, a i ∈ H i) ∧ g = (List.ofFn a).prod := by
  have hg : g ∈ ⨆ i, H i := top ▸ mem_top g
  induction hg using iSup_induction' with
  | hp i x hx =>
    refine ⟨Pi.mulSingle i x, fun j => ?_, (prod_single n i x).symm⟩
    by_cases e : j = i
    · subst e; simpa using hx
    · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _
  | h1 => exact ⟨fun _ => 1, fun _ => one_mem _, by simp⟩
  | hmul x y _ _ h1 h2 =>
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, rfl⟩ := h2
    exact ⟨a * b, fun i => mul_mem (ha i) (hb i),
      prod_mul_prod n a b fun i j e => comm i j e _ (ha i) _ (hb j)⟩

/-- A group with a symplectic family is the iterated central product of the groups `H_i`, or of any
groups `E` isomorphic to them. The pair at the index `0` is glued last. -/
theorem glued_of_family {ι : Type v} (E : ι → Type u) [∀ i, Group (E i)] : ∀ (L : List ι), L ≠ [] →
    ∀ (G : Type u) [Group G], IsExtraspecial p G → Nat.card G = p ^ (1 + 2 * L.length) →
      ∀ z : G, zpowers z = center G → ∀ x y : Fin L.length → G, IsFamily z x y →
        (∀ k, Nonempty (E (L.get k) ≃* hyper x y k)) → Glued E L G := by
  intro L
  induction L with
  | nil => exact fun h => absurd rfl h
  | cons i L ih =>
    intro _ G _ h hG z hz x y F iso
    obtain ⟨e0⟩ := iso 0
    have e0 : E i ≃* hyper x y 0 := e0
    have := h.finite
    rcases eq_or_ne L [] with rfl | hL
    · have top : hyper x y 0 = ⊤ := eq_top_of_card_eq _ (by rw [card_hyper h hz F, hG]; rfl)
      exact .single i G (e0.trans ((MulEquiv.subgroupCongr top).trans topEquiv))
    · have hab := F.pair 0
      obtain ⟨cH, -, int, inter, cC, eC, card⟩ := split h hz hab
      have eH : closure {x 0, y 0} = hyper x y 0 := rfl
      rw [eH] at cH int inter cC eC card
      let C := centralizer (hyper x y 0 : Set G)
      -- the rest of the family lies in `C`
      have sub (k : Fin L.length) : hyper x y k.succ ≤ C := fun c hc =>
        mem_centralizer_iff.2 fun d hd => F.commute (Fin.succ_ne_zero k).symm d hd c hc
      have zC : z ∈ C := center_le_centralizer _ (hz ▸ mem_zpowers z)
      let x' : Fin L.length → C := fun k => ⟨x k.succ, sub k (x_mem x y _)⟩
      let y' : Fin L.length → C := fun k => ⟨y k.succ, sub k (y_mem x y _)⟩
      have F' : IsFamily (⟨z, zC⟩ : C) x' y' :=
        IsFamily.of_map (φ := C.subtype) C.subtype_injective
          (F.comp (Fin.succ_injective L.length))
      have hz' : zpowers (⟨z, zC⟩ : C) = center C := by
        apply map_injective C.subtype_injective
        rw [cC, MonoidHom.map_zpowers]; exact hz
      have eC : IsExtraspecial p C := eC fun ab => by
        obtain ⟨k⟩ : Nonempty (Fin L.length) := ⟨⟨0, List.length_pos_iff.2 hL⟩⟩
        refine z_ne h hz ?_
        rw [← F.pair k.succ]
        exact commutatorElement_eq_one_iff_mul_comm.2
          (ab _ (sub k (x_mem x y _)) _ (sub k (y_mem x y _)))
      have cardC : Nat.card C = p ^ (1 + 2 * L.length) := by
        refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (card.symm.trans ?_)
        rw [hG, ← pow_add, List.length_cons]; congr 1; ring
      have glC : Glued E L C := ih hL C eC cardC _ hz' x' y' F' fun k => by
        obtain ⟨e⟩ := iso k.succ
        have im : (hyper x' y' k).map C.subtype = hyper x y k.succ := by
          rw [hyper, MonoidHom.map_closure, Set.image_pair]; rfl
        exact ⟨e.trans ((MulEquiv.subgroupCongr im.symm).trans
          ((hyper x' y' k).equivMapOfInjective _ C.subtype_injective).symm)⟩
      let g : E i →* G := (hyper x y 0).subtype.comp e0.toMonoidHom
      have rg : g.range = hyper x y 0 := by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e0.surjective, ← MonoidHom.range_eq_map,
          range_subtype]
      have hg : Function.Injective g := (hyper x y 0).subtype_injective.comp e0.injective
      have meet : C.subtype.range ⊓ g.range = center G := by
        rw [rg, range_subtype, inf_comm]; exact inter
      obtain ⟨θ, ⟨e⟩⟩ := exists_glue C.subtype g C.subtype_injective hg
        (fun a b => (int.comm _ (e0 b).2 _ a.2).symm)
        (fun t => by
          obtain ⟨c, hc, d, hd, rfl⟩ := int.mul t
          refine ⟨⟨d, hd⟩, e0.symm ⟨c, hc⟩, ?_⟩
          have : g (e0.symm ⟨c, hc⟩) = c := congrArg Subtype.val (e0.apply_symm_apply _)
          rw [this]; exact int.comm c hc d hd)
        (meet.trans cC.symm)
        (meet.trans (by
          rw [map_center_range g hg, rg, cH]))
      exact .step i L C G θ glC e

/-- `grp.pgroups.extraspecial-central-product-decomposition.proof-split-off-a-hyperbolic-pair`. -/
theorem split_off_a_hyperbolic_pair {G : Type u} [Group G] {n : ℕ} (h : IsExtraspecial p G)
    (hG : Nat.card G = p ^ (1 + 2 * n)) {z : G} (hz : zpowers z = center G) :
    (∃ x y : Fin n → G, IsFamily z x y) ∧
    (∀ x y : Fin n → G, IsFamily z x y →
      -- the cosets are a symplectic basis of `V = G/Z` for the commutator form
      (∃ f : LinearMap.BilinForm (ZMod p) (V h),
        (∀ a b, ⁅a, b⁆ = z ^ (f (bar h a) (bar h b)).val) ∧
        ∃ B : Module.Basis (Fin n ⊕ Fin n) (ZMod p) (V h),
          (∀ i, B (.inl i) = bar h (x i)) ∧ (∀ i, B (.inr i) = bar h (y i)) ∧
          ∀ i j, f (B (.inl i)) (B (.inr j)) = (if i = j then 1 else 0) ∧
            f (B (.inr i)) (B (.inl j)) = (if i = j then -1 else 0) ∧
            f (B (.inl i)) (B (.inl j)) = 0 ∧ f (B (.inr i)) (B (.inr j)) = 0) ∧
      (∀ i, (¬ ∀ a ∈ closure {x i, y i}, ∀ b ∈ closure {x i, y i}, a * b = b * a) ∧
        Nat.card (closure {x i, y i}) = p ^ 3 ∧
        (center (closure {x i, y i})).map (closure {x i, y i}).subtype = center G) ∧
      (∀ i j, i ≠ j → ∀ a ∈ closure {x i, y i}, ∀ b ∈ closure {x j, y j}, a * b = b * a) ∧
      (∀ g : G, ∃ a : Fin n → G, (∀ i, a i ∈ closure {x i, y i}) ∧ g = (List.ofFn a).prod) ∧
      (2 ≤ n → ∀ i, closure {x i, y i} ⊓ ⨆ j ≠ i, closure {x j, y j} = center G) ∧
      (∀ i j, i ≠ j → closure {x i, y i} ⊓ closure {x j, y j} = center G) ∧
      IsIterated (fun i => closure {x i, y i}) (List.finRange n) G) ∧
    (n = 1 → ∀ a b : G, ⁅a, b⁆ = z → closure {a, b} = ⊤) := by
  have fin := h.finite
  obtain ⟨m, hm, cm, x0, y0, F0⟩ := exists_family _ G h rfl z hz
  have mn : m = n := by
    have := Nat.pow_right_injective hp.out.two_le (cm.symm.trans hG)
    omega
  subst mn
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hG' : Nat.card G = p ^ (1 + 2 * Fintype.card (Fin m)) := by rw [Fintype.card_fin, hG]
  refine ⟨⟨x0, y0, F0⟩, fun x y F => ?_, ?_⟩
  · have comm : ∀ i j, i ≠ j → ∀ a ∈ hyper x y i, ∀ b ∈ hyper x y j, a * b = b * a :=
      fun i j e => F.commute e
    have top := iSup_hyper h hz F hG'
    have ZH (i) : center G ≤ hyper x y i := centre_le_hyper hz F i
    -- an element of `H_i` that commutes with `H_i` is central
    have central {i} {g : G} (hg : g ∈ hyper x y i) (hc : ∀ a ∈ hyper x y i, a * g = g * a) :
        g ∈ center G := by
      have : (⨆ j, hyper x y j) ≤ centralizer {g} := iSup_le fun j a ha => by
        rw [mem_centralizer_singleton_iff]
        by_cases e : j = i
        · subst e; exact hc a ha
        · exact comm j i e a ha g hg
      rw [top] at this
      exact mem_center_iff.2 fun a => mem_centralizer_singleton_iff.1 (this (mem_top a))
    refine ⟨?_, fun i => ⟨fun ab => ?_, card_hyper h hz F i, (split h hz (F.pair i)).1⟩, comm,
      eq_prod _ top comm, fun hm i => ?_, fun i j e => ?_, ?_⟩
    · obtain ⟨f, hf⟩ := exists_form h hz
      have ind := independent h hz F
      have cb : Fintype.card (Fin m ⊕ Fin m) = Module.finrank (ZMod p) (V h) := by
        rw [finrank_V h hG, Fintype.card_sum, Fintype.card_fin, two_mul]
      refine ⟨f, hf, basisOfLinearIndependentOfCardEqFinrank ind cb, fun i => by simp,
        fun i => by simp, fun i j => ?_⟩
      simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Sum.elim_inl, Sum.elim_inr]
      exact values h hz F hf i j
    · exact z_ne h hz ((F.pair i).symm.trans (commutatorElement_eq_one_iff_mul_comm.2
        (ab _ (x_mem x y i) _ (y_mem x y i))))
    · refine le_antisymm (fun g hg => ?_) (le_inf (ZH i) ?_)
      · refine central (mem_inf.1 hg).1 fun a ha => ?_
        have : (⨆ j ≠ i, hyper x y j) ≤ centralizer {a} := iSup₂_le fun j e b hb =>
          mem_centralizer_singleton_iff.2 (comm j i e b hb a ha)
        exact (mem_centralizer_singleton_iff.1 (this (mem_inf.1 hg).2)).symm
      · have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
        obtain ⟨j, hj⟩ := exists_ne i
        exact (ZH j).trans (le_iSup₂_of_le (f := fun j (_ : j ≠ i) => hyper x y j) j hj le_rfl)
    · exact le_antisymm (fun g hg => central (mem_inf.1 hg).1 fun a ha =>
        comm i j e a ha g (mem_inf.1 hg).2) (le_inf (ZH i) (ZH j))
    · -- the iterated central product
      let L := (List.finRange m).reverse
      have len : L.length = m := by simp [L]
      have inj : Function.Injective L.get := List.nodup_iff_injective_get.1
        (List.nodup_reverse.2 (List.nodup_finRange m))
      exact glued_of_family (fun i => hyper x y i) L (List.ne_nil_of_length_pos (by omega)) G h
        (by rw [len, hG]) z hz _ _ (F.comp inj) fun k => ⟨MulEquiv.refl _⟩
  · rintro rfl a b hab
    exact eq_top_of_card_eq _ (by rw [card_pair h hz hab, hG])

end

end Arche.Lessons.PGroups.ExtraspecialDecomposition
