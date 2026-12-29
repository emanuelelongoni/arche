import Mathlib

/-!
Certificates for the worked solutions of the exercises `x.grp.order.zorn.11` to `16` and for the
witnesses of two false claims about homomorphisms and automorphisms.
-/

namespace Arche.Lessons.Sol.L2.B39

/-! ### Exercise 11: complements in elementary abelian groups -/

section Zorn11

abbrev E3 := ZMod 2 × ZMod 2 × ZMod 2

/-- Subsets of `E3` closed under addition and containing `0`. -/
def IsClosed3 (s : Finset E3) : Prop := (0 : E3) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s

instance : DecidablePred IsClosed3 := fun s => by unfold IsClosed3; infer_instance

abbrev Closed3 := {s : Finset E3 // IsClosed3 s}

lemma neg_E3 : ∀ a : E3, -a = a := by decide

noncomputable def closedEquiv : AddSubgroup E3 ≃ Closed3 where
  toFun K := by
    classical
    refine ⟨Finset.univ.filter (· ∈ K), ⟨by simp [K.zero_mem], fun a ha b hb => ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    exact K.add_mem ha hb
  invFun s :=
    { carrier := {x | x ∈ s.1}
      zero_mem' := s.2.1
      add_mem' := fun ha hb => s.2.2 _ ha _ hb
      neg_mem' := fun {x} hx => by
        show -x ∈ s.1
        rw [neg_E3]; exact hx }
  left_inv K := by
    ext x
    classical
    show x ∈ Finset.univ.filter _ ↔ _
    simp
  right_inv s := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

lemma mem_closedEquiv (K : AddSubgroup E3) (x : E3) : x ∈ (closedEquiv K).1 ↔ x ∈ K := by
  classical
  simp [closedEquiv]

def e100 : E3 := (1, 0, 0)

def IsCompS (s : Finset E3) : Prop :=
  (∀ x ∈ s, x = 0 ∨ x = e100 → x = 0) ∧ (∀ g : E3, g ∈ s ∨ g - e100 ∈ s)

instance : DecidablePred IsCompS := fun s => by unfold IsCompS; infer_instance

lemma mem_line (x : E3) : x ∈ AddSubgroup.zmultiples e100 ↔ x = 0 ∨ x = e100 := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : (2 : ℤ) • e100 = 0 := by decide
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; show (2 * m) • e100 = 0
      rw [mul_comm, mul_zsmul, h2, zsmul_zero]
    · right; show (2 * m + 1) • e100 = e100
      rw [add_zsmul, mul_comm, mul_zsmul, h2, zsmul_zero, zero_add, one_zsmul]
  · rintro (rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples _

lemma isCompl_iff (K : AddSubgroup E3) :
    (AddSubgroup.zmultiples e100 ⊓ K = ⊥ ∧ AddSubgroup.zmultiples e100 ⊔ K = ⊤) ↔
      IsCompS (closedEquiv K).1 := by
  unfold IsCompS
  simp only [mem_closedEquiv]
  apply and_congr
  · rw [eq_bot_iff]
    constructor
    · intro h x hx h01
      exact h ⟨(mem_line x).2 h01, hx⟩
    · rintro h x ⟨h1, h2⟩
      exact h x h2 ((mem_line x).1 h1)
  · rw [eq_top_iff]
    constructor
    · intro h g
      obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 (h (AddSubgroup.mem_top g))
      rcases (mem_line a).1 ha with rfl | rfl
      · left; rw [zero_add] at hab; rwa [← hab]
      · right; rw [← hab, add_sub_cancel_left]; exact hb
    · intro h g _
      rcases h g with hg | hg
      · exact AddSubgroup.mem_sup_right hg
      · have := AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples e100) hg
        rwa [add_sub_cancel] at this

lemma count_complements : Fintype.card {s : Closed3 // IsCompS s.1} = 4 := by decide +kernel

lemma count_order_four :
    Fintype.card {s : Closed3 // s.1.card = 4} = 7 ∧
      Fintype.card {s : Closed3 // s.1.card = 4 ∧ e100 ∈ s.1} = 3 := by decide +kernel

lemma complement_of_module (p : ℕ) [Fact p.Prime] (E : Type*) [AddCommGroup E]
    [Module (ZMod p) E] (H : AddSubgroup E) :
    ∃ K : AddSubgroup E, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤ := by
  let H' : Submodule (ZMod p) E :=
    { H.toAddSubmonoid with smul_mem' := fun c _ h => ZMod.smul_mem (K := H) h c }
  have hH' : ∀ x : E, x ∈ H' ↔ x ∈ H := fun x => Iff.rfl
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl H'
  refine ⟨K.toAddSubgroup, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have h3 : x ∈ H' ⊓ K := Submodule.mem_inf.2 ⟨(hH' x).2 h1, h2⟩
    rw [hK.inf_eq_bot] at h3
    exact AddSubgroup.mem_bot.2 ((Submodule.mem_bot _).1 h3)
  · rw [eq_top_iff]
    intro x _
    have h3 : x ∈ H' ⊔ K := by
      rw [hK.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h3
    exact AddSubgroup.add_mem_sup ((hH' a).1 ha) hb

/-- `x.grp.order.zorn.11.solution`. -/
theorem zorn11 :
    (∀ (p : ℕ) [Fact p.Prime] (E : Type*) [AddCommGroup E], (∀ g : E, p • g = 0) →
      ∀ H : AddSubgroup E, ∃ K : AddSubgroup E, H ⊓ K = ⊥ ∧ H ⊔ K = ⊤) ∧
    Nat.card {K : AddSubgroup E3 //
      AddSubgroup.zmultiples e100 ⊓ K = ⊥ ∧ AddSubgroup.zmultiples e100 ⊔ K = ⊤} = 4 ∧
    Nat.card {K : AddSubgroup E3 // Nat.card K = 4} = 7 ∧
    Nat.card {K : AddSubgroup E3 // Nat.card K = 4 ∧ e100 ∈ K} = 3 := by
  have hcard : ∀ K : AddSubgroup E3, Nat.card K = (closedEquiv K).1.card := by
    intro K
    exact Nat.subtype_card _ (mem_closedEquiv K)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ E _ hp H
    let _ : Module (ZMod p) E := AddCommGroup.zmodModule hp
    exact complement_of_module p E H
  · rw [← count_complements, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv closedEquiv isCompl_iff)
  · rw [← count_order_four.1, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv closedEquiv (fun K => by rw [hcard]))
  · rw [← count_order_four.2, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv closedEquiv
      (fun K => by rw [hcard, mem_closedEquiv]))

end Zorn11

/-! ### Exercise 12: divisible subgroups are summands -/

lemma divisible_summand {G : Type*} [AddCommGroup G] (D : AddSubgroup G)
    (hD : ∀ n : ℕ, 0 < n → ∀ d ∈ D, ∃ d' ∈ D, n • d' = d) :
    ∃ M : AddSubgroup G, D ⊓ M = ⊥ ∧ D ⊔ M = ⊤ := by
  classical
  have : IsDivisibleBy D ℕ := by
    refine (isDivisibleBy_iff_smul_surjective D ℕ).2 (fun {n} hn y => ?_)
    obtain ⟨d', hd', h⟩ := hD n (Nat.pos_of_ne_zero hn) y.1 y.2
    exact ⟨⟨d', hd'⟩, Subtype.ext h⟩
  obtain ⟨r, hr⟩ := (Module.Baer.of_isDivisibleBy D).extension_property
    D.subtype.toIntLinearMap (fun a b h => Subtype.ext h) LinearMap.id
  have hr' : ∀ d : D, r (d : G) = d := fun d => LinearMap.congr_fun hr d
  refine ⟨r.toAddMonoidHom.ker, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have : r x = ⟨x, h1⟩ := hr' ⟨x, h1⟩
    have h0 : r x = 0 := h2
    rw [h0] at this
    exact (AddSubgroup.mem_bot).2 (congrArg Subtype.val this).symm
  · rw [eq_top_iff]
    intro x _
    have h2 : x - (r x : G) ∈ r.toAddMonoidHom.ker := by
      show r (x - (r x : G)) = 0
      rw [map_sub, hr', sub_self]
    have := AddSubgroup.add_mem_sup (r x).2 h2
    rwa [add_sub_cancel] at this

/-- `x.grp.order.zorn.12.solution`. -/
theorem zorn12 :
    (∀ (G : Type*) [AddCommGroup G] (D : AddSubgroup G),
      (∀ n : ℕ, 0 < n → ∀ d ∈ D, ∃ d' ∈ D, n • d' = d) →
      ∃ M : AddSubgroup G, D ⊓ M = ⊥ ∧ D ⊔ M = ⊤) ∧
    (∃ M : AddSubgroup ℝ, (Rat.castHom ℝ).toAddMonoidHom.range ⊓ M = ⊥ ∧
      (Rat.castHom ℝ).toAddMonoidHom.range ⊔ M = ⊤) := by
  refine ⟨fun G _ D hD => divisible_summand D hD, divisible_summand _ ?_⟩
  rintro n hn _ ⟨q, rfl⟩
  refine ⟨_, ⟨q / n, rfl⟩, ?_⟩
  show n • ((q / n : ℚ) : ℝ) = (q : ℝ)
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [nsmul_eq_mul]
  push_cast
  field_simp

/-! ### Exercise 13: which properties pass to unions of chains -/

section Zorn13

universe u

variable {G : Type u} [Group G]

/-- In the union of a non-empty chain, finitely many elements lie in one member. -/
lemma finite_in_member {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    {ι : Type*} [Finite ι] (x : ι → G) (hx : ∀ i, x i ∈ sSup C) :
    ∃ H ∈ C, ∀ i, x i ∈ H := by
  have hx' : ∀ i, ∃ H ∈ C, x i ∈ H := fun i =>
    (Subgroup.mem_sSup_of_directedOn hne hC.directedOn).1 (hx i)
  choose H hH hxH using hx'
  have key : ∀ s : Set ι, s.Finite → ∃ K ∈ C, ∀ i ∈ s, H i ≤ K := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
    | @insert a s _ _ ih =>
      obtain ⟨K, hK, hle⟩ := ih
      obtain ⟨L, hL, h1, h2⟩ := hC.directedOn (H a) (hH a) K hK
      refine ⟨L, hL, fun i hi => ?_⟩
      rcases hi with rfl | hi
      · exact h1
      · exact (hle i hi).trans h2
  obtain ⟨K, hK, hle⟩ := key Set.univ Set.finite_univ
  exact ⟨K, hK, fun i => hle i trivial (hxH i)⟩

lemma one_in_member {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    {x : G} (hx : x ∈ sSup C) : ∃ H ∈ C, x ∈ H :=
  (Subgroup.mem_sSup_of_directedOn hne hC.directedOn).1 hx

lemma two_in_member {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    {x y : G} (hx : x ∈ sSup C) (hy : y ∈ sSup C) : ∃ H ∈ C, x ∈ H ∧ y ∈ H := by
  obtain ⟨H, hH, h⟩ := finite_in_member hC hne ![x, y] (fun i => by fin_cases i <;> assumption)
  exact ⟨H, hH, h 0, h 1⟩

/-- Quantifier-free conditions built from equations and inequations of words with and, or. -/
inductive Cond (α : Type) : Type
  | eq (v w : FreeGroup α) : Cond α
  | ne (v w : FreeGroup α) : Cond α
  | and (a b : Cond α) : Cond α
  | or (a b : Cond α) : Cond α

def Cond.Holds {α : Type} (val : α → G) : Cond α → Prop
  | .eq v w => FreeGroup.lift val v = FreeGroup.lift val w
  | .ne v w => FreeGroup.lift val v ≠ FreeGroup.lift val w
  | .and a b => a.Holds val ∧ b.Holds val
  | .or a b => a.Holds val ∨ b.Holds val

/-- For all `k` elements of `H` there are finitely many elements of `H` satisfying a condition. -/
def AE {k : ℕ} {I : Type} (l : I → ℕ) (φ : (i : I) → Cond (Fin k ⊕ Fin (l i)))
    (H : Subgroup G) : Prop :=
  ∀ x : Fin k → H, ∃ i : I, ∃ y : Fin (l i) → H,
    (φ i).Holds (Sum.elim (fun a => (x a : G)) (fun b => (y b : G)))

lemma ae_union {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    {k : ℕ} {I : Type} (l : I → ℕ) (φ : (i : I) → Cond (Fin k ⊕ Fin (l i)))
    (h : ∀ H ∈ C, AE l φ H) : AE l φ (sSup C) := by
  intro x
  obtain ⟨H, hH, hx⟩ := finite_in_member hC hne (fun a => (x a : G)) (fun a => (x a).2)
  obtain ⟨i, y, hy⟩ := h H hH (fun a => ⟨x a, hx a⟩)
  exact ⟨i, fun b => ⟨y b, le_sSup hH (y b).2⟩, hy⟩

lemma abelian_union {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    (h : ∀ H ∈ C, ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) :
    ∀ a ∈ sSup C, ∀ b ∈ sSup C, a * b = b * a := by
  intro a ha b hb
  obtain ⟨H, hH, h1, h2⟩ := two_in_member hC hne ha hb
  exact h H hH a h1 b h2

lemma elementwise_union {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    (P : G → Prop) (h : ∀ H ∈ C, ∀ g ∈ H, P g) : ∀ g ∈ sSup C, P g := by
  intro g hg
  obtain ⟨H, hH, h1⟩ := one_in_member hC hne hg
  exact h H hH g h1

lemma simple_union {C : Set (Subgroup G)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty)
    (h : ∀ H ∈ C, IsSimpleGroup H) : IsSimpleGroup (sSup C : Subgroup G) := by
  have hnt : Nontrivial (sSup C : Subgroup G) := by
    obtain ⟨H, hH⟩ := hne
    have := h H hH
    obtain ⟨a, b, hab⟩ := exists_pair_ne H
    exact ⟨⟨a, le_sSup hH a.2⟩, ⟨b, le_sSup hH b.2⟩, fun e =>
      hab (Subtype.ext (Subtype.mk.inj e))⟩
  refine { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  rw [or_iff_not_imp_left]
  intro hbot
  obtain ⟨n, hnN, hn1⟩ := (N.bot_or_exists_ne_one).resolve_left hbot
  obtain ⟨C0, hC0, hnC0⟩ := one_in_member hC hne n.2
  have key : ∀ H (hH : H ∈ C), C0 ≤ H → ∀ g (hg : g ∈ H), (⟨g, le_sSup hH hg⟩ : (sSup C : Subgroup G)) ∈ N := by
    intro H hH hle g hg
    have := h H hH
    let ι : H →* (sSup C : Subgroup G) := Subgroup.inclusion (le_sSup hH)
    have hK : (N.comap ι).Normal := hN.comap ι
    rcases hK.eq_bot_or_eq_top with e | e
    · have : (⟨n, hle hnC0⟩ : H) ∈ N.comap ι := hnN
      rw [e, Subgroup.mem_bot] at this
      exact absurd (Subtype.ext (Subtype.mk.inj this)) hn1
    · have : (⟨g, hg⟩ : H) ∈ N.comap ι := by rw [e]; trivial
      exact this
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ _
  obtain ⟨H, hH, hgH⟩ := one_in_member hC hne hg
  rcases hC.total hC0 hH with hle | hle
  · exact key H hH hle g hgH
  · exact key C0 hC0 le_rfl g (hle hgH)

end Zorn13

/-- The subgroup `(1/n!)ℤ` of the rationals. -/
def Qf (n : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples (1 / (n.factorial : ℚ))

lemma Qf_mono : Monotone Qf := by
  intro m n h
  unfold Qf
  rw [AddSubgroup.zmultiples_le]
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  refine ⟨(c : ℤ), ?_⟩
  have h1 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (c : ℚ) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; exact n.factorial_ne_zero (by simpa using hc)
    exact_mod_cast this
  show (c : ℤ) • (1 / (n.factorial : ℚ)) = 1 / (m.factorial : ℚ)
  rw [zsmul_eq_mul, hc]
  push_cast
  field_simp

lemma Qf_union (q : ℚ) : ∃ n, q ∈ Qf n := by
  refine ⟨q.den, q.num * ((q.den - 1).factorial : ℤ), ?_⟩
  have hd : q.den ≠ 0 := q.den_nz
  have hf : q.den.factorial = q.den * (q.den - 1).factorial := (Nat.mul_factorial_pred hd).symm
  have h1 : (((q.den - 1).factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (q.den : ℚ) ≠ 0 := by exact_mod_cast hd
  show (q.num * ((q.den - 1).factorial : ℤ)) • (1 / (q.den.factorial : ℚ)) = q
  rw [zsmul_eq_mul, hf]
  push_cast
  rw [show (q.num : ℚ) * ((q.den - 1).factorial : ℚ) * (1 / ((q.den : ℚ) * ((q.den - 1).factorial : ℚ)))
      = (q.num : ℚ) / (q.den : ℚ) by field_simp]
  exact q.num_div_den

lemma rat_not_cyclic (q : ℚ) : AddSubgroup.zmultiples q ≠ ⊤ := by
  intro h
  have : q / 2 ∈ AddSubgroup.zmultiples q := by rw [h]; trivial
  obtain ⟨k, hk⟩ := this
  simp only [zsmul_eq_mul] at hk
  by_cases hq : q = 0
  · have h1 : (1 : ℚ) ∈ AddSubgroup.zmultiples q := by rw [h]; trivial
    rw [hq, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at h1
    exact one_ne_zero h1
  · have : (2 * k : ℚ) = 1 := by
      have : (2 * (k : ℚ) - 1) * q = 0 := by linear_combination 2 * hk
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hq
    have : (2 * k : ℤ) = 1 := by exact_mod_cast this
    omega

lemma Qf_ne_top (n : ℕ) : Qf n ≠ ⊤ := rat_not_cyclic _

lemma Qf_sup : sSup (Set.range Qf) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨n, hn⟩ := Qf_union q
  exact le_sSup (s := Set.range Qf) ⟨n, rfl⟩ hn

lemma Qf_chain : IsChain (· ≤ ·) (Set.range Qf) := Qf_mono.isChain_range

abbrev Circle2 := AddCircle (1 : ℚ)

def Pn (n : ℕ) : AddSubgroup Circle2 :=
  AddSubgroup.zmultiples (((1 / (2 ^ n : ℚ)) : ℚ) : Circle2)

lemma Pn_order (n : ℕ) : addOrderOf (((1 / (2 ^ n : ℚ)) : ℚ) : Circle2) = 2 ^ n := by
  have := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 2 ^ n) (by positivity)
  simpa using this

lemma Pn_mono : Monotone Pn := by
  apply monotone_nat_of_le_succ
  intro n
  unfold Pn
  rw [AddSubgroup.zmultiples_le]
  refine ⟨2, ?_⟩
  show (2 : ℤ) • (((1 / (2 ^ (n + 1) : ℚ)) : ℚ) : Circle2) = _
  rw [← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul, pow_succ]
  push_cast
  field_simp

lemma Pn_finite (n : ℕ) : Finite (Pn n) := by
  have : IsOfFinAddOrder (((1 / (2 ^ n : ℚ)) : ℚ) : Circle2) := by
    rw [← addOrderOf_pos_iff, Pn_order]; positivity
  exact this.finite_zmultiples

lemma Pn_card (n : ℕ) : Nat.card (Pn n) = 2 ^ n := by
  rw [Pn, Nat.card_zmultiples, Pn_order]

lemma Pn_union_infinite : ¬ Finite (sSup (Set.range Pn) : AddSubgroup Circle2) := by
  intro h
  set m := Nat.card (sSup (Set.range Pn) : AddSubgroup Circle2)
  have hle : Pn m ≤ sSup (Set.range Pn) := le_sSup ⟨m, rfl⟩
  have h1 := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hle)
  rw [Pn_card] at h1
  exact absurd (Nat.lt_two_pow_self (n := m)) (by omega)

lemma rat_not_free : ¬ IsFreeGroup (Multiplicative ℚ) := by
  intro h
  let b := IsFreeGroup.basis (Multiplicative ℚ)
  have hsub : Subsingleton (IsFreeGroup.Generators (Multiplicative ℚ)) := by
    constructor
    intro i j
    by_contra hij
    classical
    let f : Multiplicative ℚ →* Equiv.Perm (Fin 3) := b.lift
      (fun k => if k = i then Equiv.swap 0 1 else Equiv.swap 1 2)
    have hr : ∀ k, b.repr (b k) = FreeGroup.of k := fun k => b.repr.apply_symm_apply _
    have h1 : f (b i) = Equiv.swap 0 1 := by
      show FreeGroup.lift _ (b.repr (b i)) = _
      rw [hr, FreeGroup.lift_apply_of]; simp
    have h2 : f (b j) = Equiv.swap 1 2 := by
      show FreeGroup.lift _ (b.repr (b j)) = _
      rw [hr, FreeGroup.lift_apply_of]; simp [Ne.symm hij]
    have hc : f (b i) * f (b j) = f (b j) * f (b i) := by
      rw [← f.map_mul, ← f.map_mul, mul_comm]
    rw [h1, h2] at hc
    exact absurd hc (by decide)
  have hcyc : ∃ g : Multiplicative ℚ, Subgroup.zpowers g = ⊤ := by
    have hr : Subgroup.closure (Set.range b) = ⊤ := by
      have := b.repr.symm.toMonoidHom.map_closure (Set.range FreeGroup.of)
      rw [FreeGroup.closure_range_of, ← Set.range_comp] at this
      have h2 : (b.repr.symm.toMonoidHom ∘ FreeGroup.of) = b := rfl
      rw [h2] at this
      rw [← this, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
      exact b.repr.symm.surjective
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators (Multiplicative ℚ)) with he | ⟨⟨i⟩⟩
    · refine ⟨1, ?_⟩
      rw [Set.range_eq_empty, Subgroup.closure_empty] at hr
      rw [Subgroup.zpowers_one_eq_bot, hr]
    · refine ⟨b i, ?_⟩
      have : Set.range b = {b i} := by
        ext x
        constructor
        · rintro ⟨j, rfl⟩
          rw [Subsingleton.elim j i]; rfl
        · rintro rfl; exact ⟨i, rfl⟩
      rw [this] at hr
      rw [Subgroup.zpowers_eq_closure, hr]
  obtain ⟨g, hg⟩ := hcyc
  apply rat_not_cyclic g.toAdd
  rw [eq_top_iff]
  intro q _
  have : Multiplicative.ofAdd q ∈ Subgroup.zpowers g := by rw [hg]; trivial
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by simpa using congrArg Multiplicative.toAdd hk⟩

lemma Qf_free (n : ℕ) : IsFreeGroup (Multiplicative (Qf n)) := by
  have hinj : Function.Injective (fun k : ℤ => k • (1 / (n.factorial : ℚ))) := by
    intro a b h
    have h0 : (1 / (n.factorial : ℚ)) ≠ 0 := by
      have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      positivity
    simp only [zsmul_eq_mul] at h
    exact_mod_cast mul_right_cancel₀ h0 h
  let e : ℤ ≃+ Qf n := AddMonoidHom.ofInjective
    (f := zmultiplesHom ℚ (1 / (n.factorial : ℚ))) hinj
  have e' : FreeGroup Unit ≃* Multiplicative (Qf n) :=
    FreeGroup.mulEquivIntOfUnique.trans (AddEquiv.toMultiplicative e)
  exact IsFreeGroup.ofMulEquiv e'

/-- `x.grp.order.zorn.13.solution`. -/
theorem zorn13 :
    -- the properties that pass, for non-empty chains
    (∀ (G : Type*) [Group G] (C : Set (Subgroup G)), IsChain (· ≤ ·) C → C.Nonempty →
      ((∀ H ∈ C, ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
        ∀ a ∈ sSup C, ∀ b ∈ sSup C, a * b = b * a) ∧
      (∀ n : ℕ, (∀ H ∈ C, ∀ g ∈ H, g ^ n = 1) → ∀ g ∈ sSup C, g ^ n = 1) ∧
      ((∀ H ∈ C, ∀ g ∈ H, IsOfFinOrder g) → ∀ g ∈ sSup C, IsOfFinOrder g) ∧
      (∀ p : ℕ, p.Prime → (∀ H ∈ C, ∀ g ∈ H, ∃ k : ℕ, orderOf g = p ^ k) →
        ∀ g ∈ sSup C, ∃ k : ℕ, orderOf g = p ^ k) ∧
      ((∀ H ∈ C, IsSimpleGroup H) → IsSimpleGroup (sSup C : Subgroup G)) ∧
      -- the conjecture: for all elements there exist elements satisfying a positive condition
      (∀ (k : ℕ) (I : Type) (l : I → ℕ) (φ : (i : I) → Cond (Fin k ⊕ Fin (l i))),
        (∀ H ∈ C, AE l φ H) → AE l φ (sSup C)) ∧
      ((∀ H ∈ C, H.Normal) → (sSup C).Normal) ∧
      ((∀ H ∈ C, ∀ g ∈ H, ∃ a ∈ H, ∃ b ∈ H, g = a * b * a⁻¹ * b⁻¹) →
        ∀ g ∈ sSup C, ∃ a ∈ sSup C, ∃ b ∈ sSup C, g = a * b * a⁻¹ * b⁻¹) ∧
      ((∀ H ∈ C, ⁅H, H⁆ = H) → ⁅sSup C, sSup C⁆ = sSup C)) ∧
    -- cyclic, finitely generated, proper and free fail on the chain (1/n!)ℤ
    (IsChain (· ≤ ·) (Set.range Qf) ∧ sSup (Set.range Qf) = ⊤ ∧
      (∀ n, IsAddCyclic (Qf n) ∧ (Qf n).FG ∧ Qf n ≠ ⊤ ∧ IsFreeGroup (Multiplicative (Qf n))) ∧
      ¬ IsAddCyclic ℚ ∧ ¬ AddGroup.FG ℚ ∧ ¬ IsFreeGroup (Multiplicative ℚ)) ∧
    -- finite fails in the Prüfer group
    (Monotone Pn ∧ (∀ n, Finite (Pn n)) ∧
      ¬ Finite (sSup (Set.range Pn) : AddSubgroup Circle2)) := by
  refine ⟨?_, ⟨Qf_chain, Qf_sup, ?_, ?_, ?_, rat_not_free⟩, Pn_mono, Pn_finite, Pn_union_infinite⟩
  · intro G _ C hC hne
    refine ⟨abelian_union hC hne, fun n h => elementwise_union hC hne _ h,
      fun h => elementwise_union hC hne _ h, fun p _ h => elementwise_union hC hne _ h,
      simple_union hC hne, fun k I l φ h => ae_union hC hne l φ h, ?_, ?_, ?_⟩
    · intro h
      constructor
      intro n hn g
      obtain ⟨H, hH, h1⟩ := one_in_member hC hne hn
      exact le_sSup hH ((h H hH).conj_mem n h1 g)
    · intro h g hg
      obtain ⟨H, hH, h1⟩ := one_in_member hC hne hg
      obtain ⟨a, ha, b, hb, e⟩ := h H hH g h1
      exact ⟨a, le_sSup hH ha, b, le_sSup hH hb, e⟩
    · intro h
      refine le_antisymm (Subgroup.commutator_le_self _) ?_
      intro g hg
      obtain ⟨H, hH, h1⟩ := one_in_member hC hne hg
      rw [← h H hH] at h1
      exact Subgroup.commutator_mono (le_sSup hH) (le_sSup hH) h1
  · intro n
    refine ⟨?_, ?_, Qf_ne_top n, Qf_free n⟩
    · unfold Qf; infer_instance
    · exact (AddSubgroup.fg_iff _).2 ⟨{1 / (n.factorial : ℚ)},
        (AddSubgroup.zmultiples_eq_closure _).symm, Set.finite_singleton _⟩
  · intro h
    obtain ⟨g, hg⟩ := h.exists_zsmul_surjective
    apply rat_not_cyclic g
    rw [eq_top_iff]
    intro x _
    exact hg x
  · intro h
    obtain ⟨S, hS, hSf⟩ := AddGroup.fg_iff.1 h
    have : ∀ s : Finset ℚ, ∃ n, ∀ x ∈ s, x ∈ Qf n := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | @insert a s _ ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm⟩ := Qf_union a
        refine ⟨max m n, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Qf_mono (le_max_left _ _) hm
        · exact Qf_mono (le_max_right _ _) (hn x hx)
    obtain ⟨n, hn⟩ := this hSf.toFinset
    apply Qf_ne_top n
    rw [eq_top_iff, ← hS, AddSubgroup.closure_le]
    exact fun x hx => hn x (hSf.mem_toFinset.2 hx)

/-- `x.grp.order.zorn.13.solution`, the counterexample without the restriction on the condition:
"there is an element of which every element is a power" says cyclic, and does not pass. -/
theorem zorn13_cyclic_condition :
    (∀ n, ∀ _ : Qf n, ∃ g₂ ∈ Qf n, ∀ h ∈ Qf n, h ∈ AddSubgroup.zmultiples g₂) ∧
    ¬ (∀ _ : (sSup (Set.range Qf) : AddSubgroup ℚ), ∃ g₂ ∈ sSup (Set.range Qf),
      ∀ h ∈ sSup (Set.range Qf), h ∈ AddSubgroup.zmultiples g₂) := by
  refine ⟨fun n _ => ⟨_, AddSubgroup.mem_zmultiples _, fun h hh => hh⟩, fun h => ?_⟩
  obtain ⟨g, -, hg⟩ := h 0
  apply rat_not_cyclic g
  rw [eq_top_iff, ← Qf_sup]
  exact hg

/-- `x.grp.order.zorn.13.solution`, both statements above together. -/
theorem zorn13_all :
    (
      -- the properties that pass, for non-empty chains
      (∀ (G : Type*) [Group G] (C : Set (Subgroup G)), IsChain (· ≤ ·) C → C.Nonempty →
        ((∀ H ∈ C, ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
          ∀ a ∈ sSup C, ∀ b ∈ sSup C, a * b = b * a) ∧
        (∀ n : ℕ, (∀ H ∈ C, ∀ g ∈ H, g ^ n = 1) → ∀ g ∈ sSup C, g ^ n = 1) ∧
        ((∀ H ∈ C, ∀ g ∈ H, IsOfFinOrder g) → ∀ g ∈ sSup C, IsOfFinOrder g) ∧
        (∀ p : ℕ, p.Prime → (∀ H ∈ C, ∀ g ∈ H, ∃ k : ℕ, orderOf g = p ^ k) →
          ∀ g ∈ sSup C, ∃ k : ℕ, orderOf g = p ^ k) ∧
        ((∀ H ∈ C, IsSimpleGroup H) → IsSimpleGroup (sSup C : Subgroup G)) ∧
        -- the conjecture: for all elements there exist elements satisfying a positive condition
        (∀ (k : ℕ) (I : Type) (l : I → ℕ) (φ : (i : I) → Cond (Fin k ⊕ Fin (l i))),
          (∀ H ∈ C, AE l φ H) → AE l φ (sSup C)) ∧
        ((∀ H ∈ C, H.Normal) → (sSup C).Normal) ∧
        ((∀ H ∈ C, ∀ g ∈ H, ∃ a ∈ H, ∃ b ∈ H, g = a * b * a⁻¹ * b⁻¹) →
          ∀ g ∈ sSup C, ∃ a ∈ sSup C, ∃ b ∈ sSup C, g = a * b * a⁻¹ * b⁻¹) ∧
        ((∀ H ∈ C, ⁅H, H⁆ = H) → ⁅sSup C, sSup C⁆ = sSup C)) ∧
      -- cyclic, finitely generated, proper and free fail on the chain (1/n!)ℤ
      (IsChain (· ≤ ·) (Set.range Qf) ∧ sSup (Set.range Qf) = ⊤ ∧
        (∀ n, IsAddCyclic (Qf n) ∧ (Qf n).FG ∧ Qf n ≠ ⊤ ∧ IsFreeGroup (Multiplicative (Qf n))) ∧
        ¬ IsAddCyclic ℚ ∧ ¬ AddGroup.FG ℚ ∧ ¬ IsFreeGroup (Multiplicative ℚ)) ∧
      -- finite fails in the Prüfer group
      (Monotone Pn ∧ (∀ n, Finite (Pn n)) ∧
        ¬ Finite (sSup (Set.range Pn) : AddSubgroup Circle2))) ∧
    (
      (∀ n, ∀ _ : Qf n, ∃ g₂ ∈ Qf n, ∀ h ∈ Qf n, h ∈ AddSubgroup.zmultiples g₂) ∧
      ¬ (∀ _ : (sSup (Set.range Qf) : AddSubgroup ℚ), ∃ g₂ ∈ sSup (Set.range Qf),
        ∀ h ∈ sSup (Set.range Qf), h ∈ AddSubgroup.zmultiples g₂)) :=
  ⟨zorn13, zorn13_cyclic_condition⟩

/-! ### Exercise 14: maximal chains of subgroups -/

section Zorn14

def Zs (n : ℕ) : AddSubgroup ℤ := AddSubgroup.zmultiples (n : ℤ)

lemma Zs_le (a b : ℕ) : Zs a ≤ Zs b ↔ b ∣ a := by
  unfold Zs
  rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]

lemma Zs_inj : Function.Injective Zs := fun a b h =>
  Nat.dvd_antisymm ((Zs_le b a).1 h.ge) ((Zs_le a b).1 h.le)

lemma Zs_surj : Function.Surjective Zs := by
  intro H
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1
    (AddSubgroup.isAddCyclic H)
  refine ⟨a.natAbs, ?_⟩
  unfold Zs
  rw [Int.zmultiples_natAbs, ha]

/-- A maximal chain of natural numbers under divisibility that contains `12`. -/
def MaxDvd (C : Set ℕ) : Prop :=
  (∀ a ∈ C, ∀ b ∈ C, a ∣ b ∨ b ∣ a) ∧ (∀ e, (∀ c ∈ C, e ∣ c ∨ c ∣ e) → e ∈ C) ∧ 12 ∈ C

def Triple (a b : ℕ) : Prop := (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 6)

def Form (C : Set ℕ) : Prop :=
  ∃ a b : ℕ, Triple a b ∧ ∃ n q : ℕ → ℕ, n 0 = 12 ∧ (∀ k, (q k).Prime) ∧
    (∀ k, n (k + 1) = n k * q k) ∧ C = {1, a, b, 12, 0} ∪ Set.range n

lemma divisors12_chains : ∀ s ∈ (Nat.divisors 12).powerset,
    (∀ a ∈ s, ∀ b ∈ s, a ∣ b ∨ b ∣ a) →
    (∀ e ∈ Nat.divisors 12, (∀ c ∈ s, e ∣ c ∨ c ∣ e) → e ∈ s) →
    s = {1, 2, 4, 12} ∨ s = {1, 2, 6, 12} ∨ s = {1, 3, 6, 12} := by decide

lemma triple_max : ∀ e ∈ Nat.divisors 12,
    ((e ∣ 2 ∨ 2 ∣ e) → (e ∣ 4 ∨ 4 ∣ e) → e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 12) ∧
    ((e ∣ 2 ∨ 2 ∣ e) → (e ∣ 6 ∨ 6 ∣ e) → e = 1 ∨ e = 2 ∨ e = 6 ∨ e = 12) ∧
    ((e ∣ 3 ∨ 3 ∣ e) → (e ∣ 6 ∨ 6 ∣ e) → e = 1 ∨ e = 3 ∨ e = 6 ∨ e = 12) := by decide

section seq

variable {n q : ℕ → ℕ} (h0 : n 0 = 12) (hq : ∀ k, (q k).Prime) (hs : ∀ k, n (k + 1) = n k * q k)
include h0 hq hs

lemma seq_pos (k : ℕ) : 0 < n k := by
  induction k with
  | zero => omega
  | succ k ih => rw [hs]; exact Nat.mul_pos ih (hq k).pos

lemma seq_strict : StrictMono n := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [hs]
  exact lt_mul_of_one_lt_right (seq_pos h0 hq hs k) (hq k).one_lt

omit h0 hq in
lemma seq_dvd {i j : ℕ} (h : i ≤ j) : n i ∣ n j := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact ih.trans ⟨_, hs _⟩

lemma seq_gt (k : ℕ) : k < n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have : n k < n (k + 1) := seq_strict h0 hq hs (Nat.lt_succ_self k)
    show k + 1 < n (k + 1)
    omega

end seq

lemma form_max (C : Set ℕ) (h : Form C) : MaxDvd C := by
  obtain ⟨a, b, hab, n, q, h0, hq, hs, rfl⟩ := h
  have hfacts : a ∣ b ∧ b ∣ 12 ∧ a ∣ 12 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h12 : ∀ k, 12 ∣ n k := fun k => h0 ▸ seq_dvd hs (Nat.zero_le k)
  have hU : ∀ u ∈ ({1, a, b, 12} : Set ℕ), ∀ v ∈ ({1, a, b, 12} : Set ℕ), u ∣ v ∨ v ∣ u := by
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    obtain ⟨h1, h2, h3⟩ := hfacts
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl dvd_rfl
      | exact Or.inl (one_dvd _)
      | exact Or.inr (one_dvd _)
      | exact Or.inl (by assumption)
      | exact Or.inr (by assumption)
  have hmem : ∀ c ∈ ({1, a, b, 12, 0} ∪ Set.range n : Set ℕ),
      c ∈ ({1, a, b, 12} : Set ℕ) ∨ c = 0 ∨ ∃ k, c = n k := by
    rintro c (hc | ⟨k, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      tauto
    · exact Or.inr (Or.inr ⟨k, rfl⟩)
  have hUdvd : ∀ u ∈ ({1, a, b, 12} : Set ℕ), u ∣ 12 := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [one_dvd _, hfacts.2.2, hfacts.2.1, dvd_rfl]
  refine ⟨?_, ?_, Or.inl (by simp)⟩
  · intro x hx y hy
    rcases hmem x hx with hx | rfl | ⟨i, rfl⟩
    · rcases hmem y hy with hy | rfl | ⟨j, rfl⟩
      · exact hU x hx y hy
      · exact Or.inl (dvd_zero _)
      · exact Or.inl ((hUdvd x hx).trans (h12 j))
    · exact Or.inr (dvd_zero _)
    · rcases hmem y hy with hy | rfl | ⟨j, rfl⟩
      · exact Or.inr ((hUdvd y hy).trans (h12 i))
      · exact Or.inl (dvd_zero _)
      · rcases le_total i j with h | h
        · exact Or.inl (seq_dvd hs h)
        · exact Or.inr (seq_dvd hs h)
  · intro e he
    by_cases he0 : e = 0
    · subst he0; exact Or.inl (by simp)
    have hcomp12 : e ∣ 12 ∨ 12 ∣ e := he 12 (Or.inl (by simp))
    rcases hcomp12 with h | h
    · have hed : e ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨h, by norm_num⟩
      have ha := he a (Or.inl (by simp))
      have hb := he b (Or.inl (by simp))
      have := triple_max e hed
      apply Or.inl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases this.1 ha hb with h | h | h | h <;> simp [h]
      · rcases this.2.1 ha hb with h | h | h | h <;> simp [h]
      · rcases this.2.2 ha hb with h | h | h | h <;> simp [h]
    · refine Or.inr ?_
      have hex : ∃ k, e ∣ n k := by
        refine ⟨e, ?_⟩
        rcases he (n e) (Or.inr ⟨e, rfl⟩) with h' | h'
        · exact h'
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) h'
          have := seq_gt h0 hq hs e
          omega
      classical
      have hk := Nat.find_spec hex
      rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with hz | hz
      · rw [hz, h0] at hk
        exact ⟨0, h0.trans (Nat.dvd_antisymm h hk)⟩
      · set m := (Nat.find hex).pred
        have hnot : ¬ e ∣ n m := Nat.find_min hex (by omega)
        have hme : n m ∣ e := by
          rcases he (n m) (Or.inr ⟨m, rfl⟩) with h' | h'
          · exact absurd h' hnot
          · exact h'
        rw [hz] at hk
        obtain ⟨t, ht⟩ := hme
        rw [Nat.succ_eq_add_one, hs, ht] at hk
        have htq : t ∣ q m := Nat.dvd_of_mul_dvd_mul_left (seq_pos h0 hq hs m) hk
        rcases (Nat.dvd_prime (hq m)).1 htq with h1 | h1
        · exact ⟨m, by rw [ht, h1, mul_one]⟩
        · exact ⟨m + 1, by rw [hs, ht, h1]⟩

lemma max_form (C : Set ℕ) (h : MaxDvd C) : Form C := by
  classical
  obtain ⟨hc, hm, h12⟩ := h
  have h1 : (1 : ℕ) ∈ C := hm 1 (fun c _ => Or.inl (one_dvd _))
  have h0 : (0 : ℕ) ∈ C := hm 0 (fun c _ => Or.inr (dvd_zero _))
  -- above twelve
  set s := (Nat.divisors 12).filter (· ∈ C) with hsdef
  have hs_mem : ∀ x, x ∈ s ↔ x ∣ 12 ∧ x ∈ C := by
    intro x
    simp [hsdef, Nat.mem_divisors]
  have hsmax : ∀ e ∈ Nat.divisors 12, (∀ c ∈ s, e ∣ c ∨ c ∣ e) → e ∈ s := by
    intro e he hce
    have he12 := (Nat.mem_divisors.1 he).1
    refine (hs_mem e).2 ⟨he12, hm e (fun c hcC => ?_)⟩
    rcases hc c hcC 12 h12 with h | h
    · exact hce c ((hs_mem c).2 ⟨h, hcC⟩)
    · exact Or.inl (he12.trans h)
  have hs3 := divisors12_chains s (Finset.mem_powerset.2 (Finset.filter_subset _ _))
    (fun a ha b hb => hc a ((hs_mem a).1 ha).2 b ((hs_mem b).1 hb).2) hsmax
  obtain ⟨a, b, hab, hsab⟩ : ∃ a b, Triple a b ∧ s = {1, a, b, 12} := by
    rcases hs3 with h | h | h
    · exact ⟨2, 4, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨2, 6, Or.inr (Or.inl ⟨rfl, rfl⟩), h⟩
    · exact ⟨3, 6, Or.inr (Or.inr ⟨rfl, rfl⟩), h⟩
  -- below twelve
  set P : ℕ → Prop := fun c => c ∈ C ∧ 12 ∣ c ∧ c ≠ 0 with hP
  have hPinf : ({c | P c}).Infinite := by
    intro hfin
    have hne : hfin.toFinset.Nonempty :=
      ⟨12, hfin.mem_toFinset.2 ⟨h12, dvd_rfl, by norm_num⟩⟩
    set M := hfin.toFinset.max' hne with hM
    have hMP : P M := hfin.mem_toFinset.1 (Finset.max'_mem _ _)
    have hle : ∀ c, P c → c ≤ M := fun c hcP => Finset.le_max' _ _ (hfin.mem_toFinset.2 hcP)
    have hdvd : ∀ c, P c → c ∣ M := by
      intro c hcP
      rcases hc c hcP.1 M hMP.1 with h | h
      · exact h
      · have h' := Nat.le_of_dvd (Nat.pos_of_ne_zero hcP.2.2) h
        rw [le_antisymm (hle c hcP) h']
    have h2 : 2 * M ∈ C := by
      refine hm _ (fun c hcC => ?_)
      by_cases hc0 : c = 0
      · subst hc0; exact Or.inl (dvd_zero _)
      rcases hc c hcC 12 h12 with h | h
      · exact Or.inr (h.trans (hMP.2.1.trans (dvd_mul_left _ _)))
      · exact Or.inr ((hdvd c ⟨hcC, h, hc0⟩).trans (dvd_mul_left _ _))
    have hM0 := hMP.2.2
    have := hle (2 * M) ⟨h2, hMP.2.1.trans (dvd_mul_left _ _), by omega⟩
    omega
  set n := Nat.nth P with hn
  have hnmono : StrictMono n := Nat.nth_strictMono hPinf
  have hnP : ∀ k, P (n k) := fun k => Nat.nth_mem_of_infinite hPinf k
  have hrange : Set.range n = {c | P c} := Nat.range_nth_of_infinite hPinf
  have hn0 : n 0 = 12 := by
    have h12P : P 12 := ⟨h12, dvd_rfl, by norm_num⟩
    have : (12 : ℕ) ∈ Set.range n := by rw [hrange]; exact h12P
    obtain ⟨k, hk⟩ := this
    have h1 : n 0 ≤ 12 := hk ▸ hnmono.monotone (Nat.zero_le k)
    have h2 : 12 ≤ n 0 := Nat.le_of_dvd (Nat.pos_of_ne_zero (hnP 0).2.2) (hnP 0).2.1
    omega
  have hdvd : ∀ i j, i ≤ j → n i ∣ n j := by
    intro i j hij
    rcases hc (n i) (hnP i).1 (n j) (hnP j).1 with h | h
    · exact h
    · have h' := Nat.le_of_dvd (Nat.pos_of_ne_zero (hnP i).2.2) h
      rw [le_antisymm (hnmono.monotone hij) h']
  have hstep : ∀ k, ∃ r : ℕ, r.Prime ∧ n (k + 1) = n k * r := by
    intro k
    obtain ⟨t, ht⟩ := hdvd k (k + 1) (Nat.le_succ k)
    have hlt : n k < n (k + 1) := hnmono (Nat.lt_succ_self k)
    have hkpos : 0 < n k := Nat.pos_of_ne_zero (hnP k).2.2
    have ht1 : t ≠ 1 := by
      rintro rfl; rw [mul_one] at ht; omega
    set r := t.minFac with hr
    have hrp : r.Prime := Nat.minFac_prime ht1
    by_cases htr : t = r
    · exact ⟨r, hrp, htr ▸ ht⟩
    exfalso
    have he1 : n (k) * r ∣ n (k + 1) := by
      rw [ht]; exact mul_dvd_mul_left _ (Nat.minFac_dvd t)
    have heC : n k * r ∈ C := by
      refine hm _ (fun c hcC => ?_)
      by_cases hc0 : c = 0
      · subst hc0; exact Or.inl (dvd_zero _)
      rcases hc c hcC 12 h12 with h | h
      · exact Or.inr (h.trans ((hnP k).2.1.trans (dvd_mul_right _ _)))
      · have : c ∈ Set.range n := by rw [hrange]; exact ⟨hcC, h, hc0⟩
        obtain ⟨j, rfl⟩ := this
        rcases le_or_gt j k with hj | hj
        · exact Or.inr ((hdvd j k hj).trans (dvd_mul_right _ _))
        · exact Or.inl (he1.trans (hdvd (k + 1) j hj))
    have : n k * r ∈ Set.range n := by
      rw [hrange]
      exact ⟨heC, (hnP k).2.1.trans (dvd_mul_right _ _),
        Nat.mul_ne_zero (hnP k).2.2 hrp.ne_zero⟩
    obtain ⟨j, hj⟩ := this
    have hlow : n k < n j := by rw [hj]; exact lt_mul_of_one_lt_right hkpos hrp.one_lt
    have htpos : t ≠ 0 := by
      rintro rfl; rw [mul_zero] at ht; omega
    have hhigh : n j < n (k + 1) := by
      rw [hj, ht]
      refine Nat.mul_lt_mul_of_pos_left ?_ hkpos
      exact lt_of_le_of_ne (Nat.minFac_le (Nat.pos_of_ne_zero htpos)) (Ne.symm htr)
    have h1 := hnmono.lt_iff_lt.1 hlow
    have h2 := hnmono.lt_iff_lt.1 hhigh
    omega
  choose q hq hqs using hstep
  refine ⟨a, b, hab, n, q, hn0, hq, hqs, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl (by simp [hx0])
    rcases hc x hx 12 h12 with h | h
    · have : x ∈ s := (hs_mem x).2 ⟨h, hx⟩
      rw [hsab] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      apply Or.inl
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · right; rw [hrange]; exact ⟨hx, h, hx0⟩
  · rintro (hx | ⟨k, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have hsC : ∀ y ∈ ({1, a, b, 12} : Finset ℕ), y ∈ C := fun y hy =>
        ((hs_mem y).1 (hsab ▸ hy)).2
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact hsC _ (by simp)
      · exact hsC _ (by simp)
      · exact h12
      · exact h0
    · exact (hnP k).1

lemma isMaxChain_iff (T : Set (AddSubgroup ℤ)) :
    (IsMaxChain (· ≤ ·) T ∧ Zs 12 ∈ T) ↔ MaxDvd (Zs ⁻¹' T) := by
  have hT : Zs '' (Zs ⁻¹' T) = T := Set.image_preimage_eq T Zs_surj
  constructor
  · rintro ⟨⟨hchain, hmax⟩, h12⟩
    refine ⟨?_, ?_, h12⟩
    · intro a ha b hb
      rcases eq_or_ne a b with rfl | hab
      · exact Or.inl dvd_rfl
      rcases hchain ha hb (fun e => hab (Zs_inj e)) with h | h
      · exact Or.inr ((Zs_le _ _).1 h)
      · exact Or.inl ((Zs_le _ _).1 h)
    · intro e he
      have hc : IsChain (· ≤ ·) (insert (Zs e) T) := by
        refine hchain.insert (fun K hK _ => ?_)
        obtain ⟨c, rfl⟩ := Zs_surj K
        rcases he c hK with h | h
        · exact Or.inr ((Zs_le _ _).2 h)
        · exact Or.inl ((Zs_le _ _).2 h)
      have := hmax hc (Set.subset_insert _ _)
      show Zs e ∈ T
      rw [this]; exact Set.mem_insert _ _
  · rintro ⟨hc, hm, h12⟩
    refine ⟨⟨?_, ?_⟩, h12⟩
    · intro H hH K hK _
      obtain ⟨a, rfl⟩ := Zs_surj H
      obtain ⟨b, rfl⟩ := Zs_surj K
      rcases hc a hH b hK with h | h
      · exact Or.inr ((Zs_le _ _).2 h)
      · exact Or.inl ((Zs_le _ _).2 h)
    · intro t ht hsub
      refine Set.Subset.antisymm hsub (fun H hH => ?_)
      obtain ⟨e, rfl⟩ := Zs_surj H
      refine hm e (fun c hcT => ?_)
      rcases eq_or_ne e c with rfl | hec
      · exact Or.inl dvd_rfl
      rcases ht hH (hsub hcT) (fun h => hec (Zs_inj h)) with h | h
      · exact Or.inr ((Zs_le _ _).1 h)
      · exact Or.inl ((Zs_le _ _).1 h)

lemma not_countable_max :
    ¬ {T : Set (AddSubgroup ℤ) | IsMaxChain (· ≤ ·) T ∧ Zs 12 ∈ T}.Countable := by
  intro hcount
  set q : (ℕ → Bool) → ℕ → ℕ := fun x k => if x k then 3 else 2 with hq
  set n : (ℕ → Bool) → ℕ → ℕ := fun x k => Nat.rec 12 (fun j v => v * q x j) k with hn
  have hn0 : ∀ x, n x 0 = 12 := fun _ => rfl
  have hns : ∀ x k, n x (k + 1) = n x k * q x k := fun _ _ => rfl
  have hqp : ∀ x k, (q x k).Prime := by
    intro x k
    show (if x k then 3 else 2 : ℕ).Prime
    split
    · exact Nat.prime_three
    · exact Nat.prime_two
  set D : (ℕ → Bool) → Set ℕ := fun x => {1, 2, 4, 12, 0} ∪ Set.range (n x) with hD
  have hform : ∀ x, Form (D x) := fun x =>
    ⟨2, 4, Or.inl ⟨rfl, rfl⟩, n x, q x, hn0 x, hqp x, hns x, rfl⟩
  set F : (ℕ → Bool) → Set (AddSubgroup ℤ) := fun x => Zs '' D x with hF
  have hmem : ∀ x, F x ∈ {T : Set (AddSubgroup ℤ) | IsMaxChain (· ≤ ·) T ∧ Zs 12 ∈ T} := by
    intro x
    refine (isMaxChain_iff _).2 ?_
    rw [Zs_inj.preimage_image]
    exact form_max _ (hform x)
  have hbelow : ∀ x, {c | c ∈ D x ∧ 12 ∣ c ∧ c ≠ 0} = Set.range (n x) := by
    intro x
    ext c
    constructor
    · rintro ⟨hc | hc, h1, h2⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · exact ⟨0, rfl⟩
        · exact absurd rfl h2
      · exact hc
    · rintro ⟨k, rfl⟩
      refine ⟨Or.inr ⟨k, rfl⟩, ?_, (seq_pos (hn0 x) (hqp x) (hns x) k).ne'⟩
      exact hn0 x ▸ seq_dvd (hns x) (Nat.zero_le k)
  have hinj : Function.Injective F := by
    intro x y h
    have h1 : D x = D y := (Set.image_injective.2 Zs_inj) h
    have h2 : Set.range (n x) = Set.range (n y) := by
      rw [← hbelow, ← hbelow, h1]
    have h3 : n x = n y := ((seq_strict (hn0 x) (hqp x) (hns x)).range_inj_of_wellFoundedLT
      (seq_strict (hn0 y) (hqp y) (hns y))).1 h2
    funext k
    have h4 : n x k * q x k = n x k * q y k := by
      rw [← hns, h3, ← hns]
    have h5 : q x k = q y k :=
      Nat.eq_of_mul_eq_mul_left (seq_pos (hn0 x) (hqp x) (hns x) k) h4
    change (if x k then 3 else 2 : ℕ) = (if y k then 3 else 2) at h5
    cases hx : x k <;> cases hy : y k <;> simp [hx, hy] at h5 ⊢
  have : Countable (ℕ → Bool) := by
    have := hcount.to_subtype
    exact Function.Injective.countable (f := fun x => (⟨F x, hmem x⟩ :
      {T : Set (AddSubgroup ℤ) | IsMaxChain (· ≤ ·) T ∧ Zs 12 ∈ T}))
      (fun x y h => hinj (Subtype.mk.inj h))
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hf (fun k => !(f k k))
  have := congrFun hm m
  simp at this

/-- `x.grp.order.zorn.14.solution`. -/
theorem zorn14 :
    (∀ (G : Type*) [Group G] (C : Set (Subgroup G)), IsChain (· ≤ ·) C →
      ∃ M, IsMaxChain (· ≤ ·) M ∧ C ⊆ M) ∧
    (∀ (P : Type*) [PartialOrder P] (C : Set P), IsChain (· ≤ ·) C →
      ∃ M, IsMaxChain (· ≤ ·) M ∧ C ⊆ M) ∧
    (∀ T : Set (AddSubgroup ℤ),
      (IsMaxChain (· ≤ ·) T ∧ AddSubgroup.zmultiples (12 : ℤ) ∈ T) ↔
      ∃ d₁ d₂ : ℕ, ((d₁ = 2 ∧ d₂ = 4) ∨ (d₁ = 2 ∧ d₂ = 6) ∨ (d₁ = 3 ∧ d₂ = 6)) ∧
        ∃ n q : ℕ → ℕ, n 0 = 12 ∧ (∀ k, (q k).Prime) ∧ (∀ k, n (k + 1) = n k * q k) ∧
          T = {⊤, AddSubgroup.zmultiples (d₁ : ℤ), AddSubgroup.zmultiples (d₂ : ℤ),
              AddSubgroup.zmultiples (12 : ℤ), ⊥} ∪
            Set.range (fun k => AddSubgroup.zmultiples (n k : ℤ))) ∧
    ¬ {T : Set (AddSubgroup ℤ) |
      IsMaxChain (· ≤ ·) T ∧ AddSubgroup.zmultiples (12 : ℤ) ∈ T}.Countable := by
  refine ⟨fun G _ C hC => hC.exists_maxChain, fun P _ C hC => hC.exists_maxChain, ?_,
    not_countable_max⟩
  intro T
  have himg : ∀ (a b : ℕ) (n : ℕ → ℕ), Zs '' ({1, a, b, 12, 0} ∪ Set.range n) =
      {⊤, AddSubgroup.zmultiples (a : ℤ), AddSubgroup.zmultiples (b : ℤ),
        AddSubgroup.zmultiples (12 : ℤ), ⊥} ∪
      Set.range (fun k => AddSubgroup.zmultiples (n k : ℤ)) := by
    intro a b n
    have h1 : Zs 1 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact ⟨x, by simp⟩
    have h0 : Zs 0 = ⊥ := by simp [Zs]
    rw [Set.image_union, ← Set.range_comp]
    simp only [Set.image_insert_eq, Set.image_singleton, h1, h0]
    rfl
  refine (isMaxChain_iff T).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, b, hab, n, q, h0, hq, hs, e⟩ := max_form _ h
    refine ⟨a, b, hab, n, q, h0, hq, hs, ?_⟩
    rw [← himg, ← e, Set.image_preimage_eq T Zs_surj]
  · rintro ⟨a, b, hab, n, q, h0, hq, hs, e⟩
    rw [← himg] at e
    rw [e, Zs_inj.preimage_image]
    exact form_max _ ⟨a, b, hab, n, q, h0, hq, hs, rfl⟩

end Zorn14

/-! ### Exercise 15: injective partial functions -/

/-- A set of pairs that is the graph of an injective partial function. -/
def InjGraph {X Y : Type*} (S : Set (X × Y)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, (a.1 = b.1 ↔ a.2 = b.2)

/-- `x.grp.order.zorn.15.solution`. -/
theorem zorn15 (X Y : Type*) :
    (∀ C : Set (Set (X × Y)), (∀ S ∈ C, InjGraph S) → IsChain (· ⊆ ·) C → InjGraph (⋃₀ C)) ∧
    (∃ M : Set (X × Y), InjGraph M ∧ (∀ S, InjGraph S → M ⊆ S → S = M) ∧
      ((∀ x, ∃ y, (x, y) ∈ M) ∨ (∀ y, ∃ x, (x, y) ∈ M))) ∧
    (Nonempty (X ↪ Y) ∨ Nonempty (Y ↪ X)) := by
  have chain : ∀ C : Set (Set (X × Y)), (∀ S ∈ C, InjGraph S) → IsChain (· ⊆ ·) C →
      InjGraph (⋃₀ C) := by
    rintro C hC hch a ⟨S, hS, ha⟩ b ⟨T, hT, hb⟩
    rcases hch.total hS hT with h | h
    · exact hC T hT a (h ha) b hb
    · exact hC S hS a ha b (h hb)
  obtain ⟨M, hM⟩ := zorn_subset {S : Set (X × Y) | InjGraph S}
    (fun c hc hch => ⟨⋃₀ c, chain c hc hch, fun s hs => Set.subset_sUnion_of_mem hs⟩)
  have hMi : InjGraph M := hM.prop
  have hmax : ∀ S, InjGraph S → M ⊆ S → S = M := fun S hS h =>
    (hM.eq_of_subset hS h).symm
  have dich : (∀ x, ∃ y, (x, y) ∈ M) ∨ (∀ y, ∃ x, (x, y) ∈ M) := by
    by_contra h
    rw [not_or, not_forall, not_forall] at h
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
    rw [not_exists] at hx hy
    have hbig : InjGraph (insert (x, y) M) := by
      intro a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · simp
      · constructor
        · intro e
          have : x = b.1 := e
          exact absurd (this ▸ hb : (x, b.2) ∈ M) (hx _)
        · intro e
          have : y = b.2 := e
          exact absurd (this ▸ hb : (b.1, y) ∈ M) (hy _)
      · constructor
        · intro e
          have : a.1 = x := e
          exact absurd (this ▸ ha : (x, a.2) ∈ M) (hx _)
        · intro e
          have : a.2 = y := e
          exact absurd (this ▸ ha : (a.1, y) ∈ M) (hy _)
      · exact hMi a ha b hb
    have := hmax _ hbig (Set.subset_insert _ _)
    exact hx y (this ▸ Set.mem_insert _ _)
  refine ⟨chain, ⟨M, hMi, hmax, dich⟩, ?_⟩
  rcases dich with h | h
  · choose f hf using h
    exact Or.inl ⟨⟨f, fun a b e => (hMi _ (hf a) _ (hf b)).2 e⟩⟩
  · choose f hf using h
    exact Or.inr ⟨⟨f, fun a b e => (hMi _ (hf a) _ (hf b)).1 e⟩⟩

/-! ### Exercise 16: non-generators -/

def NonGen {G : Type*} [Group G] (x : G) : Prop :=
  ∀ X : Set G, Subgroup.closure (insert x X) = ⊤ → Subgroup.closure X = ⊤

lemma nonGen_iff {G : Type*} [Group G] (x : G) :
    NonGen x ↔ ∀ M : Subgroup G, IsCoatom M → x ∈ M := by
  constructor
  · intro h M hM
    by_contra hx
    have h1 : Subgroup.closure (insert x (M : Set G)) = ⊤ := by
      refine hM.2 _ (lt_of_le_of_ne ?_ ?_)
      · intro m hm
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hm)
      · intro e
        apply hx
        rw [e]; exact Subgroup.subset_closure (Set.mem_insert _ _)
    have := h _ h1
    rw [Subgroup.closure_eq] at this
    exact hM.1 this
  · intro h X hX
    by_contra hne
    have closure_top : ∀ H : Subgroup G, Subgroup.closure X ≤ H → x ∈ H → H = ⊤ := by
      intro H hXH hxH
      rw [eq_top_iff, ← hX, Subgroup.closure_le]
      exact Set.insert_subset hxH (fun y hy => hXH (Subgroup.subset_closure hy))
    have hx : x ∉ Subgroup.closure X := fun hx => hne (closure_top _ le_rfl hx)
    obtain ⟨M, hXM, hM⟩ := zorn_le_nonempty₀ {H : Subgroup G | x ∉ H} (fun c hc hch y hy => by
      refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
      intro hxs
      obtain ⟨H, hH, hxH⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hxs
      exact hc hH hxH) (Subgroup.closure X) hx
    have hco : IsCoatom M := by
      refine ⟨fun e => hM.prop (e ▸ Subgroup.mem_top x), fun K hK => ?_⟩
      refine closure_top K (hXM.trans hK.le) ?_
      by_contra hxK
      exact hK.not_ge (hM.le_of_ge hxK hK.le)
    exact hM.prop (h M hco)

lemma rat_no_coatom (M : Subgroup (Multiplicative ℚ)) : ¬ IsCoatom M := by
  intro hM
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt hM.1.lt_top
  have htop : M ⊔ Subgroup.zpowers x = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne le_sup_left (fun e => hx ?_))
    rw [e]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  have half : ∀ z : Multiplicative ℚ, ∃ w, w ^ (2 : ℤ) = z := by
    intro z
    refine ⟨Multiplicative.ofAdd (z.toAdd / 2), Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    push_cast; ring
  obtain ⟨w, hw⟩ := half x
  obtain ⟨m, hm, t, ⟨k, rfl⟩, e⟩ := Subgroup.mem_sup.1 (htop ▸ Subgroup.mem_top w)
  set n : ℤ := 1 - 2 * k with hn
  have hn0 : n ≠ 0 := by omega
  have hxn : x ^ n ∈ M := by
    have : x ^ n = m ^ (2 : ℤ) := by
      have h2 : m ^ (2 : ℤ) * x ^ (k * 2) = x := by
        rw [zpow_mul, ← mul_zpow, e, hw]
      rw [hn, zpow_sub, zpow_one, mul_comm 2 k]
      exact mul_inv_eq_iff_eq_mul.2 h2.symm
    rw [this]; exact zpow_mem hm _
  apply hM.1
  rw [eq_top_iff]
  intro y _
  have hroot : Multiplicative.ofAdd (y.toAdd / n) ^ n = y := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  obtain ⟨m', hm', t', ⟨j, rfl⟩, e'⟩ := Subgroup.mem_sup.1
    (htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (y.toAdd / n)))
  rw [← hroot, ← e', mul_zpow]
  refine mul_mem (zpow_mem hm' _) ?_
  show (x ^ j) ^ n ∈ M
  rw [← zpow_mul, mul_comm, zpow_mul]
  exact zpow_mem hxn _

lemma int_coatom (p : ℕ) (hp : p.Prime) : IsCoatom (Zs p) := by
  constructor
  · intro h
    have : Zs 1 ≤ Zs p := by rw [h]; exact le_top
    exact hp.not_dvd_one ((Zs_le _ _).1 this)
  · intro K hK
    obtain ⟨d, rfl⟩ := Zs_surj K
    have h1 : d ∣ p := (Zs_le _ _).1 hK.le
    rcases hp.eq_one_or_self_of_dvd d h1 with rfl | rfl
    · rw [eq_top_iff]
      intro z _
      exact ⟨z, by simp⟩
    · exact absurd hK (lt_irrefl _)

lemma int_coatom_iff (H : AddSubgroup ℤ) : IsCoatom H ↔ ∃ p : ℕ, p.Prime ∧ H = Zs p := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := Zs_surj H
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact h.1 (eq_top_iff.2 (fun z _ => ⟨z, by simp⟩))
    have hp := Nat.minFac_prime hd1
    have hle : Zs d ≤ Zs d.minFac := (Zs_le _ _).2 (Nat.minFac_dvd d)
    refine ⟨d.minFac, hp, ?_⟩
    by_contra hne
    exact (int_coatom _ hp).1 (h.2 _ (lt_of_le_of_ne hle hne))
  · rintro ⟨p, hp, rfl⟩
    exact int_coatom p hp

abbrev C12 := Multiplicative (ZMod 12)

def a12 : C12 := Multiplicative.ofAdd 1

lemma pow12 (y : C12) : y ^ 12 = 1 := by revert y; decide

lemma mem_zp (y g : C12) : g ∈ Subgroup.zpowers y ↔ ∃ k : Fin 12, y ^ (k : ℕ) = g := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.2 h : g ∈ Submonoid.powers y)
    refine ⟨⟨k % 12, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    exact (pow_eq_pow_mod k (pow12 y)).symm
  · rintro ⟨k, rfl⟩
    exact pow_mem (Subgroup.mem_zpowers y) _

lemma mem_a2 (g : C12) : g ∈ Subgroup.zpowers (a12 ^ 2) ↔ g ^ 6 = 1 := by
  rw [mem_zp]; revert g; decide

lemma mem_a3 (g : C12) : g ∈ Subgroup.zpowers (a12 ^ 3) ↔ g ^ 4 = 1 := by
  rw [mem_zp]; revert g; decide

lemma card_C12 : Nat.card C12 = 12 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma coatom_of_card (H : Subgroup C12) (p : ℕ) (hp : p.Prime) (h : Nat.card H * p = 12) :
    IsCoatom H := by
  constructor
  · rintro rfl
    rw [Subgroup.card_top, card_C12] at h
    have := hp.two_le
    omega
  · intro K hK
    obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hK.le
    obtain ⟨d, hd⟩ := Subgroup.card_subgroup_dvd_card K
    rw [card_C12] at hd
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hcd : c * d = p := by
      apply Nat.eq_of_mul_eq_mul_left hHpos
      rw [← mul_assoc, ← hc, ← hd, h]
    have hc1 : c ≠ 1 := by
      intro hc1
      rw [hc1, mul_one] at hc
      exact hK.ne (Subgroup.eq_of_le_of_card_ge hK.le hc.le)
    have hcp : c = p := by
      rcases hp.eq_one_or_self_of_dvd c ⟨d, hcd.symm⟩ with e | e
      · exact absurd e hc1
      · exact e
    apply Subgroup.eq_top_of_card_eq
    rw [card_C12, hc, hcp, h]

lemma card_a2 : Nat.card (Subgroup.zpowers (a12 ^ 2)) = 6 := by
  rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]; decide

lemma card_a3 : Nat.card (Subgroup.zpowers (a12 ^ 3)) = 4 := by
  rw [Nat.card_zpowers, orderOf_eq_iff (by norm_num)]; decide

lemma C12_coatom_iff (M : Subgroup C12) :
    IsCoatom M ↔ M = Subgroup.zpowers (a12 ^ 2) ∨ M = Subgroup.zpowers (a12 ^ 3) := by
  have c2 : IsCoatom (Subgroup.zpowers (a12 ^ 2)) :=
    coatom_of_card _ 2 Nat.prime_two (by rw [card_a2])
  have c3 : IsCoatom (Subgroup.zpowers (a12 ^ 3)) :=
    coatom_of_card _ 3 Nat.prime_three (by rw [card_a3])
  constructor
  · intro hM
    have hdvd := Subgroup.card_subgroup_dvd_card M
    rw [card_C12] at hdvd
    have hne : Nat.card M ≠ 12 := fun h =>
      hM.1 (Subgroup.eq_top_of_card_eq M (by rw [card_C12, h]))
    have hle : Nat.card M ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
    have h64 : Nat.card M ∣ 6 ∨ Nat.card M ∣ 4 := by
      have key : ∀ n < 13, n ∣ 12 → n ≠ 12 → n ∣ 6 ∨ n ∣ 4 := by decide
      exact key _ (by omega) hdvd hne
    have hpow : ∀ g ∈ M, g ^ Nat.card M = 1 := by
      intro g hg
      have := pow_card_eq_one' (x := (⟨g, hg⟩ : M))
      exact congrArg Subtype.val this
    have sub : ∀ (k : ℕ), Nat.card M ∣ k → ∀ g ∈ M, g ^ k = 1 := by
      rintro k ⟨c, rfl⟩ g hg
      rw [pow_mul, hpow g hg, one_pow]
    rcases h64 with h | h
    · left
      have hMle : M ≤ Subgroup.zpowers (a12 ^ 2) := fun g hg => (mem_a2 g).2 (sub 6 h g hg)
      rcases hMle.eq_or_lt with e | e
      · exact e
      · exact absurd (hM.2 _ e) c2.1
    · right
      have hMle : M ≤ Subgroup.zpowers (a12 ^ 3) := fun g hg => (mem_a3 g).2 (sub 4 h g hg)
      rcases hMle.eq_or_lt with e | e
      · exact e
      · exact absurd (hM.2 _ e) c3.1
  · rintro (rfl | rfl)
    exacts [c2, c3]

lemma C12_inf : Subgroup.zpowers (a12 ^ 2) ⊓ Subgroup.zpowers (a12 ^ 3) =
    Subgroup.zpowers (a12 ^ 6) := by
  ext g
  rw [Subgroup.mem_inf, mem_a2, mem_a3, mem_zp]
  revert g; decide

lemma C12_nonGen (x : C12) : NonGen x ↔ x = 1 ∨ x = a12 ^ 6 := by
  have h1 : NonGen x ↔ x ∈ Subgroup.zpowers (a12 ^ 6) := by
    rw [nonGen_iff, ← C12_inf, Subgroup.mem_inf]
    constructor
    · intro h
      exact ⟨h _ ((C12_coatom_iff _).2 (Or.inl rfl)), h _ ((C12_coatom_iff _).2 (Or.inr rfl))⟩
    · rintro ⟨h2, h3⟩ M hM
      rcases (C12_coatom_iff M).1 hM with rfl | rfl
      exacts [h2, h3]
  rw [h1, mem_zp]
  clear h1
  revert x; decide

open DihedralGroup in
lemma D4_nonGen (x : DihedralGroup 4) : NonGen x ↔ x = 1 ∨ x = r 2 := by
  have gen : ∀ (H : Subgroup (DihedralGroup 4)), r 1 ∈ H → sr 0 ∈ H → H = ⊤ := by
    intro H h1 h2
    have hr : ∀ i : ZMod 4, r i ∈ H := by
      intro i
      have : r i = (r 1 : DihedralGroup 4) ^ i.val := by
        rw [r_one_pow, ZMod.natCast_zmod_val]
      rw [this]; exact pow_mem h1 _
    rw [eq_top_iff]
    rintro (i | i) _
    · exact hr i
    · have := mul_mem h2 (hr i)
      rwa [sr_mul_r, zero_add] at this
  have proper : ∀ (g : DihedralGroup 4), g ^ 2 = 1 ∨ g ^ 4 = 1 →
      (∃ h : DihedralGroup 4, h * g ≠ g * h) → Subgroup.closure ({g} : Set (DihedralGroup 4)) ≠ ⊤ := by
    rintro g _ ⟨h, hh⟩ htop
    apply hh
    rw [← Subgroup.zpowers_eq_closure] at htop
    obtain ⟨k, rfl⟩ : h ∈ Subgroup.zpowers g := by rw [htop]; trivial
    exact ((Commute.refl g).zpow_left k).eq
  constructor
  · intro h
    by_contra hx
    rw [not_or] at hx
    have cases' : ∀ y : DihedralGroup 4, y ≠ 1 → y ≠ r 2 →
        y = r 1 ∨ y = r 3 ∨ ∃ j : ZMod 4, y = sr j := by decide
    rcases cases' x hx.1 hx.2 with rfl | rfl | ⟨j, rfl⟩
    · refine proper (sr 0) (by decide) ⟨r 1, by decide⟩ (h {sr 0} (gen _ ?_ ?_))
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    · refine proper (sr 0) (by decide) ⟨r 1, by decide⟩ (h {sr 0} (gen _ ?_ ?_))
      · have h3 : (r 3 : DihedralGroup 4) ∈ Subgroup.closure (insert (r 3) {sr 0}) :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have e : (r 3 : DihedralGroup 4) ^ 3 = r 1 := by decide
        exact e ▸ pow_mem h3 3
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    · have nc : ∀ j : ZMod 4, (r 1 : DihedralGroup 4) * sr j ≠ sr j * r 1 := by decide
      refine proper (r 1) (Or.inr (by decide)) ⟨sr j, (nc j).symm⟩ (h {r 1} (gen _ ?_ ?_))
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · have hs : sr j ∈ Subgroup.closure (insert (sr j) {r (1 : ZMod 4)}) :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        have hr : r 1 ∈ Subgroup.closure (insert (sr j) {r (1 : ZMod 4)}) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
        have e : ∀ j : ZMod 4, (sr j : DihedralGroup 4) * r 1 ^ (-j).val = sr 0 := by decide
        exact e j ▸ mul_mem hs (pow_mem hr _)
  · rintro (rfl | rfl)
    · intro X hX
      rw [eq_top_iff, ← hX, Subgroup.closure_le]
      exact Set.insert_subset (one_mem _) Subgroup.subset_closure
    · intro X hX
      have comm : ∃ a ∈ X, ∃ b ∈ X, a * b ≠ b * a := by
        by_contra hcon
        have hc : ∀ a ∈ insert (r 2) X, ∀ b ∈ insert (r 2) X, a * b = b * a := by
          have central : ∀ g : DihedralGroup 4, r 2 * g = g * r 2 := by decide
          rintro a ha b hb
          rcases ha with rfl | ha
          · exact central b
          rcases hb with rfl | hb
          · exact (central a).symm
          by_contra hab
          exact hcon ⟨a, ha, b, hb, hab⟩
        have := Subgroup.isMulCommutative_closure (k := insert (r 2) X) (fun a ha b hb _ => hc a ha b hb)
        rw [hX] at this
        have hcomm : ∀ a b : DihedralGroup 4, a * b = b * a := fun a b => by
          have := this.is_comm.comm ⟨a, Subgroup.mem_top _⟩ ⟨b, Subgroup.mem_top _⟩
          exact congrArg Subtype.val this
        exact absurd (hcomm (r 1) (sr 0)) (by decide)
      obtain ⟨a, ha, b, hb, hab⟩ := comm
      have key : ∀ a b : DihedralGroup 4, a * b ≠ b * a → a * b * a⁻¹ * b⁻¹ = r 2 := by decide
      have h2 : r 2 ∈ Subgroup.closure X := by
        rw [← key a b hab]
        have ha' := Subgroup.subset_closure (k := X) ha
        have hb' := Subgroup.subset_closure (k := X) hb
        exact mul_mem (mul_mem (mul_mem ha' hb') (inv_mem ha')) (inv_mem hb')
      rw [eq_top_iff, ← hX, Subgroup.closure_le]
      exact Set.insert_subset h2 Subgroup.subset_closure

/-- `x.grp.order.zorn.16.solution`. -/
theorem zorn16 :
    (∀ (G : Type*) [Group G] (x : G),
      (∀ X : Set G, Subgroup.closure (insert x X) = ⊤ → Subgroup.closure X = ⊤) ↔
      ∀ M : Subgroup G, IsCoatom M → x ∈ M) ∧
    ((∀ M : Subgroup (Multiplicative ℚ), ¬ IsCoatom M) ∧
      ∀ x : Multiplicative ℚ, NonGen x) ∧
    ((∀ H : AddSubgroup ℤ, IsCoatom H ↔ ∃ p : ℕ, p.Prime ∧ H = AddSubgroup.zmultiples (p : ℤ)) ∧
      ∀ x : Multiplicative ℤ, NonGen x ↔ x = 1) ∧
    ((∀ M : Subgroup C12,
        IsCoatom M ↔ M = Subgroup.zpowers (a12 ^ 2) ∨ M = Subgroup.zpowers (a12 ^ 3)) ∧
      Subgroup.zpowers (a12 ^ 2) ⊓ Subgroup.zpowers (a12 ^ 3) = Subgroup.zpowers (a12 ^ 6) ∧
      ∀ x : C12, NonGen x ↔ x = 1 ∨ x = a12 ^ 6) ∧
    (∀ x : DihedralGroup 4, NonGen x ↔ x = 1 ∨ x = DihedralGroup.r 2) := by
  refine ⟨fun G _ x => nonGen_iff x,
    ⟨rat_no_coatom, fun x => (nonGen_iff x).2 (fun M hM => absurd hM (rat_no_coatom M))⟩,
    ⟨int_coatom_iff, fun x => ?_⟩, ⟨C12_coatom_iff, C12_inf, C12_nonGen⟩, D4_nonGen⟩
  constructor
  · intro h
    have h' := (nonGen_iff x).1 h
    have hdvd : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x.toAdd := by
      intro p hp
      have hc : IsCoatom (AddSubgroup.toSubgroup (Zs p)) :=
        (OrderIso.isCoatom_iff AddSubgroup.toSubgroup (Zs p)).2 (int_coatom p hp)
      exact Int.mem_zmultiples_iff.1 (h' _ hc)
    apply Multiplicative.toAdd.injective
    show x.toAdd = 0
    by_contra h0
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (x.toAdd.natAbs + 1)
    have h1 := Int.natAbs_dvd_natAbs.2 (hdvd p hp)
    rw [Int.natAbs_natCast] at h1
    have := Nat.le_of_dvd (Int.natAbs_pos.2 h0) h1
    omega
  · rintro rfl
    exact (nonGen_iff _).2 (fun M _ => one_mem M)

/-! ### Witness: a rule on cosets need not be a map -/

lemma coset_rule_iff (m n : ℤ) :
    (∃ g : ℤ ⧸ AddSubgroup.zmultiples m → ℤ ⧸ AddSubgroup.zmultiples n,
      ∀ x : ℤ, g x = (x : ℤ ⧸ AddSubgroup.zmultiples n)) ↔
    AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n := by
  constructor
  · rintro ⟨g, hg⟩ x hx
    have h0 : (x : ℤ ⧸ AddSubgroup.zmultiples m) = ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples m) :=
      (QuotientAddGroup.eq_zero_iff x).2 hx
    have := congrArg g h0
    rw [hg, hg] at this
    exact (QuotientAddGroup.eq_zero_iff x).1 this
  · intro h
    refine ⟨QuotientAddGroup.map _ _ (AddMonoidHom.id ℤ) h, fun x => rfl⟩

/-- `grp.homs.false-any-rule-on-cosets.witness`. -/
theorem any_rule_on_cosets :
    (¬ ∃ g : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ) → ZMod 4,
      ∀ x : ℤ, g x = (x : ZMod 4)) ∧
    (((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) = ((6 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) ∧
      ((0 : ℤ) : ZMod 4) ≠ ((6 : ℤ) : ZMod 4) ∧ ((6 : ℤ) : ZMod 4) = 2 ∧
      (Int.castAddHom (ZMod 4)).ker = AddSubgroup.zmultiples (4 : ℤ) ∧
      ¬ AddSubgroup.zmultiples (6 : ℤ) ≤ (Int.castAddHom (ZMod 4)).ker) ∧
    (¬ ∃ g : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ) → ℤ ⧸ AddSubgroup.zmultiples (3 : ℤ),
      ∀ x : ℤ, g x = (x : ℤ ⧸ AddSubgroup.zmultiples (3 : ℤ))) ∧
    (∀ m n : ℤ,
      ((∃ g : ℤ ⧸ AddSubgroup.zmultiples m → ℤ ⧸ AddSubgroup.zmultiples n,
          ∀ x : ℤ, g x = (x : ℤ ⧸ AddSubgroup.zmultiples n)) ↔
        AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n) ∧
      (AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n ↔ n ∣ m)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] (f : G →* H) (N : Subgroup G) [N.Normal],
        ∃ g : G ⧸ N → H, ∀ a : G, g a = f a) := by
  have h06 : ((0 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) =
      ((6 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ)) := by
    rw [QuotientAddGroup.mk_zero]
    exact ((QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)).symm
  have no : ¬ ∃ g : ℤ ⧸ AddSubgroup.zmultiples (6 : ℤ) → ZMod 4,
      ∀ x : ℤ, g x = (x : ZMod 4) := by
    rintro ⟨g, hg⟩
    have := congrArg g h06
    rw [hg, hg] at this
    exact absurd this (by decide)
  have hker : (Int.castAddHom (ZMod 4)).ker = AddSubgroup.zmultiples (4 : ℤ) := by
    ext x
    rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd x 4
  have le_iff : ∀ m n : ℤ,
      AddSubgroup.zmultiples m ≤ AddSubgroup.zmultiples n ↔ n ∣ m := fun m n => by
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
  refine ⟨no, ⟨h06, by decide, by decide, hker, ?_⟩, ?_,
    fun m n => ⟨coset_rule_iff m n, le_iff m n⟩, ?_⟩
  · rw [hker, le_iff]; decide
  · rw [coset_rule_iff, le_iff]; decide
  · intro h
    obtain ⟨g, hg⟩ := h (Multiplicative ℤ) (Multiplicative (ZMod 4))
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 4)))
      (Subgroup.zpowers (Multiplicative.ofAdd (6 : ℤ)))
    have e : ((1 : Multiplicative ℤ) :
          Multiplicative ℤ ⧸ Subgroup.zpowers (Multiplicative.ofAdd (6 : ℤ))) =
        (Multiplicative.ofAdd (6 : ℤ) : Multiplicative ℤ) := by
      rw [QuotientGroup.mk_one]
      exact ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)).symm
    have := congrArg g e
    rw [hg, hg] at this
    exact absurd this (by decide)

/-! ### Witness: automorphism groups can be non-trivial cyclic -/

abbrev C3 := Multiplicative (ZMod 3)
abbrev S3 := Equiv.Perm (Fin 3)
abbrev D4 := DihedralGroup 4

lemma card_C3 : Nat.card C3 = 3 := by rw [Nat.card_eq_fintype_card]; rfl

lemma card_autC3 : Nat.card (MulAut C3) = 2 := by
  rw [IsCyclic.card_mulAut, card_C3]; decide

lemma cyclic_two (G : Type) [Group G] (h : Nat.card G = 2) :
    IsCyclic G ∧ Nontrivial G ∧ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : IsCyclic G := isCyclic_of_prime_card h
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨hc, Finite.one_lt_card_iff_nontrivial.1 (by omega), ⟨?_⟩⟩
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have : IsCyclic (Multiplicative (ZMod 2)) := isCyclic_of_prime_card h2
  exact mulEquivOfCyclicCardEq (h.trans h2.symm)

def s01 : S3 := Equiv.swap 0 1
def s12 : S3 := Equiv.swap 1 2

lemma S3_words : ∀ g : S3, g = 1 ∨ g = s01 ∨ g = s12 ∨ g = s01 * s12 ∨ g = s12 * s01 ∨
    g = s01 * s12 * s01 := by unfold s01 s12; decide

lemma S3_center : Subgroup.center S3 = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have key : ∀ g : S3, s01 * g = g * s01 → s12 * g = g * s12 → g = 1 := by
    unfold s01 s12; decide
  exact key g (Subgroup.mem_center_iff.1 hg _) (Subgroup.mem_center_iff.1 hg _)

lemma conj_ker (G : Type*) [Group G] : (MulAut.conj : G →* MulAut G).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have := congrArg (fun f : MulAut G => f x) h
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  · intro h
    ext x
    rw [MulAut.conj_apply, MulAut.one_apply, ← h x, mul_inv_cancel_right]

lemma conj_S3_surj : Function.Surjective (MulAut.conj : S3 →* MulAut S3) := by
  have inj : Function.Injective (MulAut.conj : S3 →* MulAut S3) := by
    rw [← MonoidHom.ker_eq_bot_iff, conj_ker, S3_center]
  let T := {p : S3 × S3 // p.1 * p.1 = 1 ∧ p.2 * p.2 = 1 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2}
  have hT : Fintype.card T = 6 := by decide
  have h01 : s01 * s01 = 1 ∧ s12 * s12 = 1 ∧ s01 ≠ 1 ∧ s12 ≠ 1 ∧ s01 ≠ s12 := by
    unfold s01 s12; decide
  let F : MulAut S3 → T := fun φ => ⟨(φ s01, φ s12), by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show φ s01 * φ s01 = 1
      rw [← map_mul, h01.1, map_one]
    · show φ s12 * φ s12 = 1
      rw [← map_mul, h01.2.1, map_one]
    · exact fun e => h01.2.2.1 (φ.injective (e.trans (map_one φ).symm))
    · exact fun e => h01.2.2.2.1 (φ.injective (e.trans (map_one φ).symm))
    · exact fun e => h01.2.2.2.2 (φ.injective e)⟩
  have Finj : Function.Injective F := by
    intro φ ψ h
    have h1 : φ s01 = ψ s01 := congrArg (fun t : T => t.1.1) h
    have h2 : φ s12 = ψ s12 := congrArg (fun t : T => t.1.2) h
    ext1 g
    rcases S3_words g with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2]
  have : Finite (MulAut S3) := Finite.of_injective F Finj
  have hle : Nat.card (MulAut S3) ≤ Nat.card S3 := by
    have h1 := Nat.card_le_card_of_injective F Finj
    rw [Nat.card_eq_fintype_card (α := T), hT] at h1
    have : Nat.card S3 = 6 := by
      rw [Nat.card_eq_fintype_card]; rfl
    omega
  exact (Function.Injective.bijective_of_nat_card_le inj hle).2

def rot : Finset D4 := {DihedralGroup.r 1, DihedralGroup.r 3}

open DihedralGroup

/-- `r i ↦ r i`, `sr i ↦ sr (i + 1)`. -/
def outerFun : D4 → D4
  | r i => r i
  | sr i => sr (i + 1)

def outerInv : D4 → D4
  | r i => r i
  | sr i => sr (i - 1)

def outer : MulAut D4 where
  toFun := outerFun
  invFun := outerInv
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
  map_mul' := by decide

instance inn_normal (G : Type*) [Group G] : (MulAut.conj : G →* MulAut G).range.Normal := by
  constructor
  rintro _ ⟨g, rfl⟩ φ
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

lemma card_autD4_le : Finite (MulAut D4) ∧ Nat.card (MulAut D4) ≤ 8 := by
  let T := {p : D4 × D4 // (p.1 ^ 4 = 1 ∧ p.1 ^ 2 ≠ 1) ∧
    (p.2 ^ 2 = 1 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 ^ 2)}
  have hT : Fintype.card T = 8 := by decide
  have h1 : (r 1 : D4) ^ 4 = 1 ∧ (r 1 : D4) ^ 2 ≠ 1 := by decide
  have h2 : (sr 0 : D4) ^ 2 = 1 ∧ (sr 0 : D4) ≠ 1 ∧ (sr 0 : D4) ≠ (r 1) ^ 2 := by decide
  let F : MulAut D4 → T := fun φ => ⟨(φ (r 1), φ (sr 0)), by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · show φ (r 1) ^ 4 = 1
      rw [← map_pow, h1.1, map_one]
    · show φ (r 1) ^ 2 ≠ 1
      rw [← map_pow]
      exact fun e => h1.2 (φ.injective (e.trans (map_one φ).symm))
    · show φ (sr 0) ^ 2 = 1
      rw [← map_pow, h2.1, map_one]
    · exact fun e => h2.2.1 (φ.injective (e.trans (map_one φ).symm))
    · show φ (sr 0) ≠ φ (r 1) ^ 2
      rw [← map_pow]
      exact fun e => h2.2.2 (φ.injective e)⟩
  have Finj : Function.Injective F := by
    intro φ ψ h
    have e1 : φ (r 1) = ψ (r 1) := congrArg (fun t : T => t.1.1) h
    have e2 : φ (sr 0) = ψ (sr 0) := congrArg (fun t : T => t.1.2) h
    have hr : ∀ i : ZMod 4, φ (r i) = ψ (r i) := by
      intro i
      have : r i = (r 1 : D4) ^ i.val := by rw [r_one_pow, ZMod.natCast_zmod_val]
      rw [this, map_pow, map_pow, e1]
    ext1 g
    rcases g with i | i
    · exact hr i
    · have : sr i = (sr 0 : D4) * r i := by rw [sr_mul_r, zero_add]
      rw [this, map_mul, map_mul, e2, hr]
  refine ⟨Finite.of_injective F Finj, ?_⟩
  have := Nat.card_le_card_of_injective F Finj
  rwa [Nat.card_eq_fintype_card (α := T), hT] at this

lemma card_innD4 : Nat.card (MulAut.conj : D4 →* MulAut D4).range = 4 := by
  have hk : ∀ g : D4, g ∈ (MulAut.conj : D4 →* MulAut D4).ker ↔ g = 1 ∨ g = r 2 := by
    intro g
    rw [conj_ker, Subgroup.mem_center_iff]
    revert g; decide
  have h2 : Nat.card (MulAut.conj : D4 →* MulAut D4).ker = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hk), Nat.card_eq_fintype_card]
    decide
  have h8 : Nat.card D4 = 8 := by rw [DihedralGroup.nat_card]
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAut.conj : D4 →* MulAut D4).ker
  rw [h2, h8, Nat.card_congr
    (QuotientGroup.quotientKerEquivRange (MulAut.conj : D4 →* MulAut D4)).toEquiv] at this
  omega

lemma card_outD4 : Nat.card (MulAut D4 ⧸ (MulAut.conj : D4 →* MulAut D4).range) = 2 := by
  obtain ⟨hfin, hle⟩ := card_autD4_le
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MulAut.conj : D4 →* MulAut D4).range
  rw [card_innD4] at h
  have hout : outer ∉ (MulAut.conj : D4 →* MulAut D4).range := by
    rintro ⟨g, hg⟩
    have key : ∀ g : D4, ¬ (g * r 1 * g⁻¹ = r 1 ∧ g * sr 0 * g⁻¹ = sr 1) := by decide
    apply key g
    have h1 := congrArg (fun f : MulAut D4 => f (r 1)) hg
    have h2 := congrArg (fun f : MulAut D4 => f (sr 0)) hg
    exact ⟨h1, h2⟩
  have hne : Nat.card (MulAut D4 ⧸ (MulAut.conj : D4 →* MulAut D4).range) ≠ 1 := by
    intro h1
    have hi : (MulAut.conj : D4 →* MulAut D4).range.index = 1 := h1
    rw [Subgroup.index_eq_one] at hi
    exact hout (hi ▸ Subgroup.mem_top _)
  have hpos : 0 < Nat.card (MulAut D4 ⧸ (MulAut.conj : D4 →* MulAut D4).range) := Nat.card_pos
  omega

/-- `grp.homs.false-aut-not-cyclic.witness`. -/
theorem aut_not_cyclic :
    (IsCyclic (MulAut C3) ∧ Nontrivial (MulAut C3) ∧
      Nonempty (MulAut C3 ≃* Multiplicative (ZMod 2))) ∧
    (IsCyclic (MulAut D4 ⧸ (MulAut.conj : D4 →* MulAut D4).range) ∧
      Nontrivial (MulAut D4 ⧸ (MulAut.conj : D4 →* MulAut D4).range) ∧
      Nonempty (MulAut D4 ⧸ (MulAut.conj : D4 →* MulAut D4).range ≃* Multiplicative (ZMod 2))) ∧
    Nonempty (MulAut S3 ≃* S3 ⧸ Subgroup.center S3) ∧
    (Nat.card (MulAut C3) = 2 ∧
      (∀ N : Subgroup C3, Nat.card (C3 ⧸ N) = 1 ∨ Nat.card (C3 ⧸ N) = 3) ∧
      ∀ N : Subgroup C3, ∀ [N.Normal], ¬ Nonempty (MulAut C3 ≃* C3 ⧸ N)) ∧
    ¬ (∀ (G : Type) [Group G], IsCyclic (MulAut G) → Subsingleton (MulAut G)) ∧
    ¬ (∀ (G : Type) [Group G], IsCyclic (MulAut G ⧸ (MulAut.conj : G →* MulAut G).range) →
        Subsingleton (MulAut G ⧸ (MulAut.conj : G →* MulAut G).range)) := by
  have a := cyclic_two (MulAut C3) card_autC3
  have o := cyclic_two _ card_outD4
  have quot : ∀ N : Subgroup C3, Nat.card (C3 ⧸ N) = 1 ∨ Nat.card (C3 ⧸ N) = 3 := by
    intro N
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [card_C3] at h
    exact (Nat.dvd_prime Nat.prime_three).1 ⟨_, h⟩
  refine ⟨a, o, ?_, ⟨card_autC3, quot, ?_⟩, ?_, ?_⟩
  · have e := QuotientGroup.quotientKerEquivOfSurjective (MulAut.conj : S3 →* MulAut S3)
      conj_S3_surj
    exact ⟨e.symm.trans (QuotientGroup.quotientMulEquivOfEq (conj_ker S3))⟩
  · rintro N _ ⟨e⟩
    have h := Nat.card_congr e.toEquiv
    rw [card_autC3] at h
    rcases quot N with q | q <;> omega
  · intro h
    have := h C3 a.1
    exact not_subsingleton_iff_nontrivial.2 a.2.1 this
  · intro h
    have := h D4 o.1
    exact not_subsingleton_iff_nontrivial.2 o.2.1 this

end Arche.Lessons.Sol.L2.B39
