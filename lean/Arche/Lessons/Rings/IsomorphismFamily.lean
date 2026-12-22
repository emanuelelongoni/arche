import Mathlib

namespace Arche.Rings.IsomorphismFamily

open Ideal.Quotient (mk)

section
variable {R : Type*} [Ring R] (S : Subring R) (I : Ideal R) [I.IsTwoSided]

def joined : Subring R where
  carrier := {x | ∃ s ∈ S, ∃ i ∈ I, s + i = x}
  zero_mem' := ⟨0, S.zero_mem, 0, I.zero_mem, zero_add _⟩
  one_mem' := ⟨1, S.one_mem, 0, I.zero_mem, add_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, S.add_mem ha hc, _, I.add_mem hb hd, by abel⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, S.neg_mem ha, _, I.neg_mem hb, by abel⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨_, S.mul_mem ha hc, _,
      I.add_mem (I.add_mem (I.mul_mem_left a hd) (I.mul_mem_right c hb)) (I.mul_mem_left b hd),
      by noncomm_ring⟩

theorem subringSum :
    (∀ x, x ∈ joined S I ↔ ∃ s ∈ S, ∃ i ∈ I, s + i = x) ∧
    ((∃ J : Ideal R, J.IsTwoSided ∧ (J : Set R) = (joined S I : Set R)) ↔ joined S I = ⊤) := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  constructor
  · rintro ⟨J, _, e⟩
    have h : (1 : R) ∈ (J : Set R) := e.symm ▸ (joined S I).one_mem
    have ht := (Ideal.eq_top_iff_one J).mpr h
    exact SetLike.coe_injective (e.symm.trans (congrArg (fun K : Ideal R => (K : Set R)) ht))
  · intro h
    exact ⟨⊤, inferInstance, by rw [h]; rfl⟩

theorem failure :
    joined (⊥ : Subring (ℤ × ℤ)) ⊥ ≠ ⊤ := by
  intro h
  obtain ⟨a, ha, b, hb, he⟩ := (subringSum _ _).1 ((1,0) : ℤ × ℤ) |>.mp
    (show (1,0) ∈ joined (⊥ : Subring (ℤ × ℤ)) ⊥ by rw [h]; trivial)
  obtain ⟨z, rfl⟩ := Subring.mem_bot.mp ha
  rw [Ideal.mem_bot.mp hb, add_zero] at he
  have p := congrArg Prod.fst he
  have q := congrArg Prod.snd he
  simp at p q
  omega

theorem diagonal :
    ¬∃ J : Ideal (ℤ × ℤ), J.IsTwoSided ∧
      (J : Set (ℤ × ℤ)) = (joined (⊥ : Subring (ℤ × ℤ)) ⊥ : Set (ℤ × ℤ)) :=
  fun h => failure ((subringSum _ _).2.mp h)

theorem contains (i : R) (hi : i ∈ I) : i ∈ joined S I :=
  ⟨0, S.zero_mem, i, hi, zero_add _⟩

def inc : S →+* joined S I :=
  Subring.inclusion (show S ≤ joined S I from fun a ha => ⟨a, ha, 0, I.zero_mem, add_zero _⟩)

abbrev inside := I.comap (joined S I).subtype

def project : S →+* (joined S I ⧸ inside S I) :=
  (mk _).comp (inc S I)

theorem onto : Function.Surjective (project S I) := by
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨s, hs, i, hi, e⟩ := z.property
  refine ⟨⟨s, hs⟩, Ideal.Quotient.eq.mpr ?_⟩
  change s - z.val ∈ I
  rw [← e, sub_add_cancel_left]
  exact I.neg_mem hi

theorem second :
    (∀ i ∈ I, i ∈ joined S I) ∧
    (∀ z : joined S I, z ∈ inside S I ↔ z.val ∈ I) ∧
    (∀ s : S, s ∈ I.comap S.subtype ↔ s.val ∈ I) ∧
    ∃ e : (S ⧸ I.comap S.subtype) ≃+* (joined S I ⧸ inside S I),
      ∀ s, e (mk _ s) = mk _ (inc S I s) := by
  have hk : RingHom.ker (project S I) = I.comap S.subtype := by
    ext s
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨contains S I, fun _ => Iff.rfl, fun _ => Iff.rfl,
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective (onto S I)), ?_⟩
  intro s
  rfl

variable {I} {J : Ideal R} [J.IsTwoSided] (h : I ≤ J)

abbrev quotientIdeal := RingHom.ker (Ideal.Quotient.factor h)

theorem membership (x : R) : mk I x ∈ quotientIdeal h ↔ x ∈ J := by
  rw [quotientIdeal, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]

theorem idealClasses :
    (quotientIdeal h).IsTwoSided ∧ ∀ z, z ∈ quotientIdeal h ↔ ∃ j ∈ J, mk I j = z := by
  refine ⟨by unfold quotientIdeal; infer_instance, ?_⟩
  intro z
  constructor
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact fun hz => ⟨x, (membership h _).mp hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (membership h _).mpr hx

theorem third :
    (quotientIdeal h).IsTwoSided ∧
    ∃ e : ((R ⧸ I) ⧸ quotientIdeal h) ≃+* (R ⧸ J),
      ∀ x, e (mk _ (mk I x)) = mk J x := by
  have hs : Function.Surjective (Ideal.Quotient.factor h) := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨mk I x, rfl⟩
  exact ⟨(idealClasses h).1, RingHom.quotientKerEquivOfSurjective hs, fun _ => rfl⟩

theorem proper (hj : J ≠ ⊤) : (1 : R ⧸ I) ∉ quotientIdeal h := by
  rw [← map_one (mk I), membership h]
  exact (Ideal.ne_top_iff_one J).mp hj

theorem equalCase (I : Ideal R) [I.IsTwoSided] :
    ∀ x, x ∈ quotientIdeal (le_refl I) ↔ x = 0 := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [membership, Ideal.Quotient.eq_zero_iff_mem]

end

def internalUnit {R : Type*} [Ring R] (J : Ideal R) (e : R) :=
  e ∈ J ∧ ∀ x ∈ J, e * x = x ∧ x * e = x

theorem six :
    let J := Ideal.span {(3 : ZMod 6)}
    J ≠ ⊤ ∧ (∀ x, x ∈ J ↔ x = 0 ∨ x = 3) ∧ internalUnit J 3 := by
  let J := Ideal.span {(3 : ZMod 6)}
  have test (x : ZMod 6) : x ∈ J ↔ x = 0 ∨ x = 3 := by
    rw [Ideal.mem_span_singleton']
    revert x
    decide
  change J ≠ ⊤ ∧ _
  refine ⟨(Ideal.ne_top_iff_one J).mpr (by rw [test]; decide), test, (test _).mpr (Or.inr rfl), ?_⟩
  intro x hx
  rcases (test x).mp hx with rfl | rfl <;> decide

theorem even : ¬∃ e, internalUnit (Ideal.span {(2 : ℤ)}) e := by
  rintro ⟨e, he, h⟩
  obtain ⟨n, hn⟩ := Ideal.mem_span_singleton.mp he
  have eq := (h 2 (Ideal.mem_span_singleton_self _)).1
  omega

section
variable {R : Type*} [Ring R] (J : Ideal R) [J.IsTwoSided]

theorem modZero (e : R) :
    internalUnit (quotientIdeal (bot_le : (⊥ : Ideal R) ≤ J)) (mk ⊥ e) ↔ internalUnit J e := by
  let h : (⊥ : Ideal R) ≤ J := bot_le
  have inj : Function.Injective (mk (⊥ : Ideal R)) := by
    intro x y he
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp he))
  constructor
  · rintro ⟨he, hu⟩
    refine ⟨(membership h e).mp he, fun x hx => ?_⟩
    obtain ⟨hl,hr⟩ := hu (mk _ x) ((membership h x).mpr hx)
    exact ⟨inj ((map_mul _ _ _).trans hl), inj ((map_mul _ _ _).trans hr)⟩
  · rintro ⟨he,hu⟩
    refine ⟨(membership h e).mpr he, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := ((idealClasses h).2 z).mp hz
    obtain ⟨hl,hr⟩ := hu x hx
    rw [← map_mul, ← map_mul, hl, hr]
    exact ⟨rfl,rfl⟩

end

theorem sixQuotient :
    let J := Ideal.span {(3 : ZMod 6)}
    J ≠ ⊤ ∧ (∀ x, x ∈ J ↔ x = 0 ∨ x = 3) ∧
    internalUnit (quotientIdeal (bot_le : (⊥ : Ideal (ZMod 6)) ≤ J)) (mk ⊥ 3) :=
  ⟨six.1, six.2.1, (modZero _ _).mpr six.2.2⟩

theorem evenQuotient :
    ¬∃ e, internalUnit (quotientIdeal (bot_le : (⊥ : Ideal ℤ) ≤ Ideal.span {2})) e := by
  rintro ⟨e,he⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e
  exact even ⟨x,(modZero _ _).mp he⟩

def inherited {R : Type*} [Ring R] (J : Ideal R) : Prop :=
  ∃ s : Ring J, ∀ x y : J, ((s.add x y : J) : R) = x.val + y.val ∧
    ((s.mul x y : J) : R) = x.val * y.val

theorem internalCriterion {R : Type*} [Ring R] (J : Ideal R) :
    inherited J ↔ ∃ e, internalUnit J e := by
  constructor
  · rintro ⟨s,hs⟩
    let : Ring J := s
    refine ⟨(1 : J).val, (1 : J).property, ?_⟩
    intro x hx
    let y : J := ⟨x,hx⟩
    exact ⟨(hs 1 y).2.symm.trans (congrArg Subtype.val (one_mul y)),
      (hs y 1).2.symm.trans (congrArg Subtype.val (mul_one y))⟩
  · rintro ⟨e,he,h⟩
    let : One J := ⟨⟨e,he⟩⟩
    let : Mul J := ⟨fun x y => ⟨x.val * y.val,J.mul_mem_left _ y.property⟩⟩
    refine ⟨Ring.ofMinimalAxioms (R := J) add_assoc zero_add neg_add_cancel ?_ ?_ ?_ ?_ ?_,
      fun x y => ⟨rfl,rfl⟩⟩
    · exact fun x y z => Subtype.ext (mul_assoc x.val y.val z.val)
    · exact fun x => Subtype.ext (h x.val x.property).1
    · exact fun x => Subtype.ext (h x.val x.property).2
    · exact fun x y z => Subtype.ext (mul_add x.val y.val z.val)
    · exact fun x y z => Subtype.ext (add_mul x.val y.val z.val)

theorem evenProper : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one,Ideal.mem_span_singleton]
  decide

theorem identityCases {R : Type*} [Ring R] {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided]
    (h : I ≤ J) (hj : J ≠ ⊤) :
    (1 : R ⧸ I) ∉ quotientIdeal h ∧
    (∀ x, x ∈ quotientIdeal (le_refl I) ↔ x = 0) ∧
    (inherited (quotientIdeal h) ↔ ∃ e, internalUnit (quotientIdeal h) e) ∧
    Ideal.span {(2 : ℤ)} ≠ ⊤ ∧ Ideal.span {(3 : ZMod 6)} ≠ ⊤ ∧
    (¬∃ e, internalUnit (quotientIdeal (bot_le : (⊥ : Ideal ℤ) ≤ Ideal.span {2})) e) ∧
    internalUnit (quotientIdeal (bot_le : (⊥ : Ideal (ZMod 6)) ≤ Ideal.span {3})) (mk ⊥ 3) :=
  ⟨proper h hj, equalCase I, internalCriterion _, evenProper, six.1, evenQuotient, sixQuotient.2.2⟩

end Arche.Rings.IsomorphismFamily
