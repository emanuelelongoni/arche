import Arche.Lessons.PGroups.ExtraspecialTools

/-!
# Symplectic families, and the decomposition of an extraspecial group into groups of order `p³`
-/

namespace Arche.Lessons.PGroups.SymplecticFamilies

open Subgroup CentralProducts ExtraspecialTools
open scoped commutatorElement

universe u v

/-- A symplectic family for `z`: `[x_i, y_i] = z`, and any two other members commute. -/
structure IsFamily {G : Type*} [Group G] {ι : Type*} (z : G) (x y : ι → G) : Prop where
  pair : ∀ i, ⁅x i, y i⁆ = z
  xx : ∀ i j, ⁅x i, x j⁆ = 1
  yy : ∀ i j, ⁅y i, y j⁆ = 1
  xy : ∀ i j, i ≠ j → ⁅x i, y j⁆ = 1

section Family

variable {G : Type*} [Group G] {ι κ : Type*} {z : G} {x y : ι → G}

theorem IsFamily.comp (F : IsFamily z x y) {σ : κ → ι} (hσ : Function.Injective σ) :
    IsFamily z (x ∘ σ) (y ∘ σ) :=
  ⟨fun _ => F.pair _, fun _ _ => F.xx _ _, fun _ _ => F.yy _ _, fun _ _ h => F.xy _ _ (hσ.ne h)⟩

theorem IsFamily.map {G' : Type*} [Group G'] (F : IsFamily z x y) (φ : G →* G') :
    IsFamily (φ z) (φ ∘ x) (φ ∘ y) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j h => ?_⟩ <;>
    simp only [Function.comp, ← map_commutatorElement]
  · rw [F.pair]
  · rw [F.xx, map_one]
  · rw [F.yy, map_one]
  · rw [F.xy i j h, map_one]

theorem IsFamily.of_map {G' : Type*} [Group G'] {φ : G →* G'} (hφ : Function.Injective φ)
    (F : IsFamily (φ z) (φ ∘ x) (φ ∘ y)) : IsFamily z x y := by
  refine ⟨fun i => hφ ?_, fun i j => hφ ?_, fun i j => hφ ?_, fun i j h => hφ ?_⟩ <;>
    rw [map_commutatorElement]
  · exact F.pair i
  · rw [map_one]; exact F.xx i j
  · rw [map_one]; exact F.yy i j
  · rw [map_one]; exact F.xy i j h

/-- A new pair that commutes with the members of a family is put in front. -/
theorem IsFamily.cons {n : ℕ} {x y : Fin n → G} (F : IsFamily z x y) {a b : G} (hab : ⁅a, b⁆ = z)
    (ax : ∀ i, a * x i = x i * a) (ay : ∀ i, a * y i = y i * a) (bx : ∀ i, b * x i = x i * b)
    (bY : ∀ i, b * y i = y i * b) :
    IsFamily z (Fin.cons a x : Fin (n + 1) → G) (Fin.cons b y : Fin (n + 1) → G) := by
  have c {u v : G} (e : u * v = v * u) : ⁅u, v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 e
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j h => ?_⟩
  · cases i using Fin.cases <;> simp [hab, F.pair]
  · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [c rfl, c (ax _), c (ax _).symm, F.xx _ _]
  · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [c rfl, c (bY _), c (bY _).symm, F.yy _ _]
  · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [absurd rfl h, c (ay _), c (bx _).symm, F.xy _ _ fun e => h (congrArg _ e)]

/-- The subgroup `H_i = ⟨x_i, y_i⟩`. -/
def hyper (x y : ι → G) (i : ι) : Subgroup G := closure {x i, y i}

theorem x_mem (x y : ι → G) (i : ι) : x i ∈ hyper x y i := subset_closure (Or.inl rfl)

theorem y_mem (x y : ι → G) (i : ι) : y i ∈ hyper x y i := subset_closure (Or.inr rfl)

/-- Elements that commute with the generators of two subgroups commute. -/
theorem closure_commute {S T : Set G} (hST : ∀ s ∈ S, ∀ t ∈ T, s * t = t * s) :
    ∀ a ∈ closure S, ∀ b ∈ closure T, a * b = b * a := by
  have h1 : closure S ≤ centralizer T := (closure_le _).2 fun s hs =>
    mem_centralizer_iff.2 fun t ht => (hST s hs t ht).symm
  have h2 : closure T ≤ centralizer (closure S : Set G) := (closure_le _).2 fun t ht =>
    mem_centralizer_iff.2 fun a ha => (mem_centralizer_iff.1 (h1 ha) t ht).symm
  exact fun a ha b hb => mem_centralizer_iff.1 (h2 hb) a ha

theorem IsFamily.commute (F : IsFamily z x y) {i j : ι} (hij : i ≠ j) :
    ∀ a ∈ hyper x y i, ∀ b ∈ hyper x y j, a * b = b * a := by
  refine closure_commute ?_
  rintro s (rfl | rfl) t (rfl | rfl)
  · exact commutatorElement_eq_one_iff_mul_comm.1 (F.xx i j)
  · exact commutatorElement_eq_one_iff_mul_comm.1 (F.xy i j hij)
  · exact (commutatorElement_eq_one_iff_mul_comm.1 (F.xy j i hij.symm)).symm
  · exact commutatorElement_eq_one_iff_mul_comm.1 (F.yy i j)

end Family

section Extraspecial

variable {G : Type u} [Group G] {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G)
  {ι : Type*} {z : G} (hz : zpowers z = center G) {x y : ι → G} (F : IsFamily z x y)

section Values

variable {f : LinearMap.BilinForm (ZMod p) (V h)}
  (hf : ∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val)
include hz F hf

/-- The values of the commutator form on a symplectic family. -/
theorem values [DecidableEq ι] (i j : ι) :
    f (bar h (x i)) (bar h (y j)) = (if i = j then 1 else 0) ∧
    f (bar h (y i)) (bar h (x j)) = (if i = j then -1 else 0) ∧
    f (bar h (x i)) (bar h (x j)) = 0 ∧ f (bar h (y i)) (bar h (y j)) = 0 := by
  have xy (i j : ι) : f (bar h (x i)) (bar h (y j)) = (if i = j then 1 else 0) := by
    split
    · next e => subst e; exact form_eq_one h hz hf (F.pair i)
    · next e => exact (form_eq_zero h hz hf).2 (commutatorElement_eq_one_iff_mul_comm.1 (F.xy i j e))
  refine ⟨xy i j, ?_,
    (form_eq_zero h hz hf).2 (commutatorElement_eq_one_iff_mul_comm.1 (F.xx i j)),
    (form_eq_zero h hz hf).2 (commutatorElement_eq_one_iff_mul_comm.1 (F.yy i j))⟩
  rw [← (form_alt h hz hf).neg_eq, xy]
  by_cases e : i = j
  · subst e; simp
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero]

end Values

include h hz F

/-- The cosets of the members of a symplectic family are linearly independent: apply `f(·, ȳ_j)` and
`f(·, x̄_j)`. -/
theorem independent [Fintype ι] :
    LinearIndependent (ZMod p) (Sum.elim (fun i => bar h (x i)) fun i => bar h (y i)) := by
  classical
  obtain ⟨f, hf⟩ := exists_form h hz
  have val := values h hz F hf
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have app (v : V h) : ∑ i, g (.inl i) * f (bar h (x i)) v + ∑ i, g (.inr i) * f (bar h (y i)) v = 0 := by
    have := congrArg (fun u => f u v) hg
    simpa [LinearMap.sum_apply] using this
  rintro (j | j)
  · simpa [(val _ _).1, (val _ _).2.2.2] using app (bar h (y j))
  · simpa [(val _ _).2.1, (val _ _).2.2.1] using app (bar h (x j))

omit F hz in
theorem sub_closure (S : Set G) : sub h (closure S) = Submodule.span (ZMod p) (bar h '' S) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    induction ha using closure_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | one => exact zero_mem _
    | mul a b _ _ h1 h2 => rw [bar_mul]; exact add_mem h1 h2
    | inv a _ h1 => rw [bar_inv]; exact neg_mem h1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, subset_closure ha, rfl⟩

omit h in
theorem centre_le_hyper (i : ι) : center G ≤ hyper x y i := by
  rw [← hz, zpowers_le, ← F.pair i, commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem (x_mem x y i) (y_mem x y i)) (inv_mem (x_mem x y i)))
    (inv_mem (y_mem x y i))

/-- The subgroup generated by a symplectic family of `n ≥ 1` pairs has order `p^(1+2n)`. -/
theorem card_closure [Fintype ι] [Nonempty ι] :
    Nat.card (closure (Set.range x ∪ Set.range y)) = p ^ (1 + 2 * Fintype.card ι) := by
  have le (i : ι) : hyper x y i ≤ closure (Set.range x ∪ Set.range y) := closure_mono (by
    rintro _ (rfl | rfl)
    exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩])
  rw [card_sub_pow h ((centre_le_hyper hz F (Classical.arbitrary ι)).trans (le _)), sub_closure,
    Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.Sum.elim_range]
  have := finrank_span_eq_card (independent h hz F)
  rw [Fintype.card_sum, ← two_mul] at this
  rw [← this]; rfl

theorem card_hyper (i : ι) : Nat.card (hyper x y i) = p ^ 3 := by
  have := card_closure h hz (F.comp (σ := fun _ : Unit => i) fun _ _ _ => rfl)
  rw [Fintype.card_unit] at this
  have e : Set.range (x ∘ fun _ : Unit => i) ∪ Set.range (y ∘ fun _ : Unit => i) = {x i, y i} := by
    ext a; simp [Function.comp_def, or_comm]
  rwa [e] at this

theorem closure_eq_top [Fintype ι] [Nonempty ι] (hG : Nat.card G = p ^ (1 + 2 * Fintype.card ι)) :
    closure (Set.range x ∪ Set.range y) = ⊤ := by
  have := h.finite
  exact eq_top_of_card_eq _ ((card_closure h hz F).trans hG.symm)

theorem iSup_hyper [Fintype ι] [Nonempty ι] (hG : Nat.card G = p ^ (1 + 2 * Fintype.card ι)) :
    ⨆ i, hyper x y i = ⊤ := by
  rw [eq_top_iff, ← closure_eq_top h hz F hG, closure_le]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact le_iSup (hyper x y) i (x_mem x y i)
  · exact le_iSup (hyper x y) i (y_mem x y i)

end Extraspecial

/-! ### Splitting off a pair -/

section Split

variable {G : Type u} [Group G] {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G)
include h

/-- A subgroup `C ≥ Z` that is not abelian and whose elements commuting with `C` are central in `G`
is extraspecial with the centre `Z`. -/
theorem subgroup_extraspecial {C : Subgroup G} (hZ : center G ≤ C)
    (hC : ∀ c ∈ C, (∀ d ∈ C, d * c = c * d) → c ∈ center G) :
    (center C).map C.subtype = center G ∧
      ((¬ ∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → IsExtraspecial p C) := by
  have := h.finite
  have cen : (center C).map C.subtype = center G := by
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hC c c.2 fun d hd => congrArg Subtype.val (mem_center_iff.1 hc ⟨d, hd⟩)
    · exact fun hc => ⟨⟨c, hZ hc⟩, mem_center_iff.2 fun d => Subtype.ext (mem_center_iff.1 hc d), rfl⟩
  refine ⟨cen, fun nab => ?_⟩
  have card : Nat.card (center C) = p := by
    rw [← h.card, ← cen]
    exact Nat.card_congr ((center C).equivMapOfInjective _ C.subtype_injective).toEquiv
  have pC : IsPGroup p C := h.pGroup.to_subgroup C
  -- the derived subgroup of `C` is not trivial and lies in `Z`, of prime order
  have der : commutator C ≤ center C := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    refine (mem_map_iff_mem C.subtype_injective).1 ?_
    rw [cen, map_commutatorElement]; exact comm_mem h _ _
  have der' : commutator C = center C := by
    refine eq_of_le_of_card_ge der ?_
    have d := card_dvd_of_le der
    rw [card] at d ⊢
    rcases (Nat.dvd_prime hp.out).1 d with e | e
    · refine absurd (fun a ha b hb => ?_) nab
      have := commutator_mem_commutator (mem_top (⟨a, ha⟩ : C)) (mem_top (⟨b, hb⟩ : C))
      rw [← commutator_def, card_eq_one.1 e, mem_bot] at this
      exact congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 this)
    · exact e.ge
  refine ⟨inferInstance, pC, der', le_antisymm ?_ ?_, card⟩
  · refine FrattiniQuotient.frattini_le (p := p) _ (fun a => ?_) der
    refine (mem_map_iff_mem C.subtype_injective).1 ?_
    rw [cen, map_pow]; exact pow_mem h _
  · rw [← der']; exact FrattiniQuotient.commutator_le_frattini pC

variable {z : G} (hz : zpowers z = center G) {a b : G} (hab : ⁅a, b⁆ = z)
include hz hab

omit h hp hz in
theorem pair_family : IsFamily z (fun _ : Unit => a) fun _ : Unit => b :=
  ⟨fun _ => hab, fun _ _ => commutatorElement_self a, fun _ _ => commutatorElement_self b,
    fun _ _ h => absurd rfl h⟩

theorem card_pair : Nat.card (closure {a, b}) = p ^ 3 := card_hyper h hz (pair_family hab) ()

omit h hp in
theorem centre_le_pair : center G ≤ closure {a, b} := centre_le_hyper hz (pair_family hab) ()

/-- Steps 2, 3 and 4 for `H = ⟨a, b⟩` and `C = C_G(H)`. -/
theorem split : (center (closure {a, b})).map (closure {a, b}).subtype = center G ∧
    IsExtraspecial p (closure {a, b}) ∧
    IsInternal (closure {a, b}) (centralizer (closure {a, b} : Set G)) ∧
    closure {a, b} ⊓ centralizer (closure {a, b} : Set G) = center G ∧
    (center (centralizer (closure {a, b} : Set G))).map (centralizer _).subtype = center G ∧
    ((¬ ∀ c ∈ centralizer (closure {a, b} : Set G), ∀ d ∈ centralizer (closure {a, b} : Set G),
      c * d = d * c) → IsExtraspecial p (centralizer (closure {a, b} : Set G))) ∧
    Nat.card G = p ^ 2 * Nat.card (centralizer (closure {a, b} : Set G)) := by
  have := h.finite
  have cH := card_pair h hz hab
  have ZH := centre_le_pair hz hab
  have ha : a ∈ closure {a, b} := subset_closure (Or.inl rfl)
  have hb : b ∈ closure {a, b} := subset_closure (Or.inr rfl)
  have nab : a * b ≠ b * a := fun e => z_ne h hz
    (hab.symm.trans (commutatorElement_eq_one_iff_mul_comm.2 e))
  have mC (g : G) : g ∈ centralizer (closure {a, b} : Set G) ↔ ⁅a, g⁆ = 1 ∧ ⁅b, g⁆ = 1 := by
    rw [centralizer_closure, mem_centralizer_iff, commutatorElement_eq_one_iff_mul_comm,
      commutatorElement_eq_one_iff_mul_comm]
    simp
  generalize hH : closure {a, b} = H at *
  -- `C` is the kernel of `g ↦ ([a, g], [b, g])`
  let φ : G →* center G × center G := MonoidHom.prod
    ((ClassTwoCommutators.rightHom (le h) a).codRestrict _ (comm_mem h a))
    ((ClassTwoCommutators.rightHom (le h) b).codRestrict _ (comm_mem h b))
  have ker : centralizer (H : Set G) = φ.ker := by
    ext g
    rw [mC, MonoidHom.mem_ker, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  -- `H ∩ C = Z`, read off from the commutator form on the plane `H/Z`
  have inter_le : center G ≤ H ⊓ centralizer (H : Set G) := le_inf ZH (center_le_centralizer _)
  have inter : H ⊓ centralizer (H : Set G) = center G := by
    refine le_antisymm ?_ inter_le
    intro c hc
    have hcH := mem_inf.1 hc
    obtain ⟨f, hf⟩ := exists_form h hz
    have F := pair_family hab
    have ind := independent h hz F
    have mem : bar h c ∈ Submodule.span (ZMod p) (bar h '' {a, b}) := by
      rw [← sub_closure, hH]; exact ⟨c, hcH.1, rfl⟩
    rw [Set.image_pair, Submodule.mem_span_pair] at mem
    obtain ⟨s, t, e⟩ := mem
    have v := values h hz F hf () ()
    have e1 := (form_eq_zero h hz hf).2 (mem_centralizer_iff.1 hcH.2 a ha)
    have e2 := (form_eq_zero h hz hf).2 (mem_centralizer_iff.1 hcH.2 b hb)
    rw [← e] at e1 e2
    simp only [map_add, map_smul, v.1, v.2.1, v.2.2.1, v.2.2.2, ite_true, smul_eq_mul, mul_zero,
      mul_one, zero_add, add_zero, mul_neg, neg_eq_zero] at e1 e2
    rw [e1, e2, zero_smul, zero_smul, add_zero, eq_comm] at e
    exact (bar_eq_zero h).1 e
  -- the product formula
  have rel : (centralizer (H : Set G)).relIndex H = p ^ 2 := by
    have := relIndex_mul_card (centralizer (H : Set G)) H
    rw [inf_comm, inter, h.card, cH] at this
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (this.trans (pow_succ p 2))
  have nor : (centralizer (H : Set G)).Normal := by rw [ker]; infer_instance
  have idx : (centralizer (H : Set G)).index ≤ p ^ 2 := by
    rw [ker, index_ker]
    refine (card_le_card_group _).trans ?_
    rw [Nat.card_prod, h.card, sq]
  have r2 := relIndex_mul_index (H := centralizer (H : Set G)) (K := H ⊔ centralizer (H : Set G))
    le_sup_right
  rw [relIndex_sup_right, rel] at r2
  have pos : 0 < p ^ 2 := pow_pos hp.out.pos 2
  have top : H ⊔ centralizer (H : Set G) = ⊤ := by
    rw [← index_eq_one]
    have p0 : 0 < (H ⊔ centralizer (H : Set G)).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    rw [← r2] at idx
    exact le_antisymm (Nat.le_of_mul_le_mul_left (by simpa using idx) pos) p0
  have int : IsInternal H (centralizer (H : Set G)) := by
    refine ⟨fun g => ?_, fun h hh k hk => mem_centralizer_iff.1 hk h hh⟩
    obtain ⟨h, hh, k, hk, e⟩ := mem_sup_of_normal_right.1 (top ▸ mem_top g)
    exact ⟨h, hh, k, hk, e.symm⟩
  have hc1 := subgroup_extraspecial h ZH fun c hc hd => by
    rw [← inter]; exact ⟨hc, mem_centralizer_iff.2 hd⟩
  have hc2 := subgroup_extraspecial h (center_le_centralizer (H : Set G)) fun c hc hd => by
    refine mem_center_iff.2 fun g => ?_
    obtain ⟨u, hu, k, hk, rfl⟩ := int.mul g
    rw [mul_assoc, hd k hk, ← mul_assoc, mem_centralizer_iff.1 hc u hu, mul_assoc]
  refine ⟨hc1.1, hc1.2 fun H => nab (H a ha b hb), int, inter, hc2.1, hc2.2, ?_⟩
  rw [← card_mul_index (centralizer (H : Set G)), ← r2, top, index_top, mul_one, mul_comm]

end Split

end Arche.Lessons.PGroups.SymplecticFamilies
