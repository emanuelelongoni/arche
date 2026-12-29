import Mathlib

/-!
Certificates for worked solutions of exercises in the foundations cluster
(group axioms 12, 13, 15, 16 and mixed sheet 01 to 04, 06 to 09).
-/

namespace Arche.Lessons.Sol.L1.B22

/-! ### group-axioms.12 -/

private lemma coprimeResiduesGroup (n : ℕ) (hn : 2 ≤ n) :
    ∃ inst : CommGroup {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1},
      (∀ a b : {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1},
        (inst.mul a b).val = (a.val * b.val) % n) ∧
      (inst.one).val = 1 ∧
      Nat.card {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1} = n.totient := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hinv : ∀ u : (ZMod n)ˣ, 1 ≤ (u : ZMod n).val ∧ (u : ZMod n).val ≤ n - 1 ∧
      Nat.gcd (u : ZMod n).val n = 1 := by
    intro u
    have h1 : Nat.Coprime (u : ZMod n).val n := ZMod.val_coe_unit_coprime u
    have h2 := ZMod.val_lt (u : ZMod n)
    refine ⟨?_, by omega, h1⟩
    rcases Nat.eq_zero_or_pos (u : ZMod n).val with h | h
    · rw [h, Nat.coprime_zero_left] at h1; omega
    · exact h
  let e : {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1} ≃ (ZMod n)ˣ :=
    { toFun := fun a => ZMod.unitOfCoprime a.val a.2.2.2
      invFun := fun u => ⟨(u : ZMod n).val, hinv u⟩
      left_inv := by
        intro a
        apply Subtype.ext
        have := a.2.1
        have := a.2.2.1
        simp only [ZMod.coe_unitOfCoprime]
        exact ZMod.val_natCast_of_lt (by omega)
      right_inv := by
        intro u
        apply Units.ext
        simp [ZMod.coe_unitOfCoprime] }
  refine ⟨e.commGroup, ?_, ?_, ?_⟩
  · intro a b
    change ((e a * e b : (ZMod n)ˣ) : ZMod n).val = _
    simp only [e, Equiv.coe_fn_mk, Units.val_mul, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_mul, ZMod.val_natCast]
  · change ((1 : (ZMod n)ˣ) : ZMod n).val = 1
    rw [Units.val_one, ZMod.val_one]
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- x.grp.foundations.group-axioms.12.solution -/
theorem coprimeResidues :
    (∀ n : ℕ, 2 ≤ n →
      ∃ inst : CommGroup {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1},
        (∀ a b : {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1},
          (inst.mul a b).val = (a.val * b.val) % n) ∧
        (inst.one).val = 1 ∧
        Nat.card {a : ℕ // 1 ≤ a ∧ a ≤ n - 1 ∧ Nat.gcd a n = 1} = n.totient) ∧
    IsEmpty {a : ℕ // 1 ≤ a ∧ a ≤ 1 - 1 ∧ Nat.gcd a 1 = 1} :=
  ⟨coprimeResiduesGroup, ⟨fun a => by have := a.2; omega⟩⟩

/-! ### group-axioms.13 -/

private lemma velocity_mem (x y : ℝ) (hx : -1 < x ∧ x < 1) (hy : -1 < y ∧ y < 1) :
    -1 < (x + y) / (1 + x * y) ∧ (x + y) / (1 + x * y) < 1 := by
  have h : 0 < 1 + x * y := by
    nlinarith [mul_pos (sub_pos.2 hx.2) (sub_pos.2 hy.2),
      mul_pos (show 0 < 1 + x by linarith [hx.1]) (show 0 < 1 + y by linarith [hy.1])]
  constructor
  · rw [lt_div_iff₀ h]
    nlinarith [mul_pos (show 0 < 1 + x by linarith [hx.1]) (show 0 < 1 + y by linarith [hy.1])]
  · rw [div_lt_one h]
    nlinarith [mul_pos (sub_pos.2 hx.2) (sub_pos.2 hy.2)]

private lemma velocity_pos (x y : ℝ) (hx : -1 < x ∧ x < 1) (hy : -1 < y ∧ y < 1) :
    0 < 1 + x * y := by
  nlinarith [mul_pos (sub_pos.2 hx.2) (sub_pos.2 hy.2),
    mul_pos (show 0 < 1 + x by linarith [hx.1]) (show 0 < 1 + y by linarith [hy.1])]

/-- x.grp.foundations.group-axioms.13.solution -/
theorem velocityAddition :
    ∃ inst : CommGroup {x : ℝ // -1 < x ∧ x < 1},
      (∀ x y : {x : ℝ // -1 < x ∧ x < 1},
        (inst.mul x y).val = (x.val + y.val) / (1 + x.val * y.val)) ∧
      (inst.one).val = 0 ∧
      (∀ x : {x : ℝ // -1 < x ∧ x < 1}, (inst.inv x).val = -x.val) := by
  let I := {x : ℝ // -1 < x ∧ x < 1}
  let m : I → I → I := fun x y =>
    ⟨(x.val + y.val) / (1 + x.val * y.val), velocity_mem _ _ x.2 y.2⟩
  let o : I := ⟨0, by norm_num, by norm_num⟩
  let i : I → I := fun x => ⟨-x.val, by linarith [x.2.2], by linarith [x.2.1]⟩
  have assoc : ∀ x y z : I, m (m x y) z = m x (m y z) := by
    intro x y z
    apply Subtype.ext
    have h1 := (velocity_pos _ _ x.2 y.2).ne'
    have h2 := (velocity_pos _ _ y.2 z.2).ne'
    have h3 := (velocity_pos _ _ (m x y).2 z.2).ne'
    have h4 := (velocity_pos _ _ x.2 (m y z).2).ne'
    simp only [m] at h3 h4 ⊢
    rw [div_eq_div_iff h3 h4]
    field_simp
    ring
  have comm : ∀ x y : I, m x y = m y x := by
    intro x y; apply Subtype.ext; simp only [m, add_comm, mul_comm]
  have one_mul : ∀ x : I, m o x = x := by
    intro x; apply Subtype.ext; simp [m, o]
  have inv_mul : ∀ x : I, m (i x) x = o := by
    intro x; apply Subtype.ext; simp [m, i, o]
  let inst : CommGroup I :=
    { mul := m
      one := o
      inv := i
      mul_assoc := assoc
      one_mul := one_mul
      mul_one := fun x => (comm x o).trans (one_mul x)
      inv_mul_cancel := inv_mul
      mul_comm := comm }
  exact ⟨inst, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-! ### group-axioms.15 -/

/-- A subset of `ZMod n` that is a group under multiplication with identity `e`
(associativity is that of `ZMod n`). -/
def IsMulGroup {n : ℕ} (S : Set (ZMod n)) (e : ZMod n) : Prop :=
  e ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, e * a = a ∧ a * e = a) ∧
    ∀ a ∈ S, ∃ b ∈ S, a * b = e ∧ b * a = e

private lemma largest_of_dec (e : ZMod 10) (S : Finset (ZMod 10))
    (h : ∀ s t : ZMod 10, e * s = s → s * t = e → s ∈ S)
    (T : Set (ZMod 10)) (hT : IsMulGroup T e) : T ⊆ (S : Set (ZMod 10)) := by
  intro s hs
  obtain ⟨t, _, ht, _⟩ := hT.2.2.2 s hs
  exact h s t (hT.2.2.1 s hs).1 ht

private lemma isMulGroup_coe {n : ℕ} (S : Finset (ZMod n)) (e : ZMod n)
    (h : e ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ (∀ a ∈ S, e * a = a ∧ a * e = a) ∧
      ∀ a ∈ S, ∃ b ∈ S, a * b = e ∧ b * a = e) : IsMulGroup (S : Set (ZMod n)) e := by
  simpa [IsMulGroup] using h

private lemma idempotentGroups (n : ℕ) [NeZero n] (e : ZMod n) (he : e * e = e) :
    let k := Nat.gcd n e.val;
    let m := Int.gcd n ((e.val : ℤ) - 1);
    let G : Set (ZMod n) := {s | k ∣ s.val ∧ Nat.Coprime s.val m};
    n = k * m ∧ Nat.Coprime k m ∧ IsMulGroup G e ∧ Nat.card G = m.totient ∧
      (∃ f : G ≃ (ZMod m)ˣ, ∀ s : G, ((f s : (ZMod m)ˣ) : ZMod m) = (s.val.val : ZMod m)) ∧
      (∀ T : Set (ZMod n), IsMulGroup T e → T ⊆ G) := by
  intro k m G
  set E := e.val with hE
  have hkE : (k : ℤ) ∣ (E : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
  have hkn : (k : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
  have hmn : (m : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_left _ _
  have hmE : (m : ℤ) ∣ (E : ℤ) - 1 := Int.gcd_dvd_right _ _
  have hcop : IsCoprime (k : ℤ) (m : ℤ) := by
    have : IsCoprime (E : ℤ) ((E : ℤ) - 1) := ⟨1, -1, by ring⟩
    exact (this.of_isCoprime_of_dvd_left hkE).of_isCoprime_of_dvd_right hmE
  have hcopN : Nat.Coprime k m := Nat.isCoprime_iff_coprime.1 hcop
  have hdvd : (n : ℤ) ∣ (E : ℤ) * ((E : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hE, ZMod.natCast_zmod_val]
    linear_combination he
  have hn : n = k * m := by
    apply Nat.dvd_antisymm
    · have h1 : n ∣ E * ((E : ℤ) - 1).natAbs := by
        have := Int.natAbs_dvd_natAbs.2 hdvd
        rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      have h2 : Nat.Coprime E ((E : ℤ) - 1).natAbs := by
        have : IsCoprime (E : ℤ) ((E : ℤ) - 1) := ⟨1, -1, by ring⟩
        have := Int.isCoprime_iff_gcd_eq_one.1 this
        rwa [Int.gcd_def, Int.natAbs_natCast] at this
      have h3 := Nat.Coprime.gcd_mul n h2
      rw [Nat.gcd_eq_left h1] at h3
      have h4 : Nat.gcd n ((E : ℤ) - 1).natAbs = m := by
        simp only [m, hE, Int.gcd_def, Int.natAbs_natCast]
      rw [h4] at h3
      exact h3 ▸ dvd_refl n
    · exact hcopN.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Int.natCast_dvd_natCast.1 hmn)
  have hm0 : m ≠ 0 := by
    intro h; rw [h, mul_zero] at hn; exact NeZero.ne n hn
  have : NeZero m := ⟨hm0⟩
  let φ : ZMod n ≃+* ZMod k × ZMod m :=
    (ZMod.ringEquivCongr hn).trans (ZMod.chineseRemainder hcopN)
  have hφ : ∀ s : ZMod n, φ s = ((s.val : ZMod k), (s.val : ZMod m)) := by
    intro s
    conv_lhs => rw [← ZMod.natCast_zmod_val s]
    rw [map_natCast]
    rfl
  have hmem : ∀ s : ZMod n, s ∈ G ↔ (φ s).1 = 0 ∧ IsUnit (φ s).2 := by
    intro s
    rw [hφ]
    simp only [ZMod.natCast_eq_zero_iff, ZMod.isUnit_iff_coprime]
    rfl
  have he1 : φ e = (0, 1) := by
    rw [hφ, ← hE]
    refine Prod.ext ?_ ?_
    · exact (ZMod.natCast_eq_zero_iff _ _).2 (Int.natCast_dvd_natCast.1 hkE)
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hmE
      push_cast at this
      exact sub_eq_zero.1 this
  have hlift : ∀ b : ZMod m, IsUnit b → φ.symm (0, b) ∈ G := by
    intro b hb
    rw [hmem, φ.apply_symm_apply]
    exact ⟨rfl, hb⟩
  have hext : ∀ s t : ZMod n, (φ s).1 = (φ t).1 → (φ s).2 = (φ t).2 → s = t :=
    fun s t h1 h2 => φ.injective (Prod.ext h1 h2)
  have hgroup : IsMulGroup G e := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmem, he1]; exact ⟨rfl, isUnit_one⟩
    · intro a ha b hb
      rw [hmem] at ha hb ⊢
      rw [map_mul]
      exact ⟨by simp [ha.1], by simpa using ha.2.mul hb.2⟩
    · intro a ha
      rw [hmem] at ha
      have : e * a = a := by
        apply hext <;> simp [he1, ha.1]
      exact ⟨this, by rw [mul_comm, this]⟩
    · intro a ha
      rw [hmem] at ha
      obtain ⟨u, hu⟩ := ha.2
      refine ⟨φ.symm (0, ((u⁻¹ : (ZMod m)ˣ) : ZMod m)), hlift _ (Units.isUnit _), ?_⟩
      have : a * φ.symm (0, ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) = e := by
        apply hext
        · simp [he1, ha.1]
        · simp [he1, ← hu]
      exact ⟨this, by rw [mul_comm, this]⟩
  have hf : ∃ f : G ≃ (ZMod m)ˣ, ∀ s : G, ((f s : (ZMod m)ˣ) : ZMod m) = (s.val.val : ZMod m) := by
    refine ⟨{ toFun := fun s => ((hmem s.val).1 s.2).2.unit
              invFun := fun u => ⟨φ.symm (0, (u : ZMod m)), hlift _ u.isUnit⟩
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · intro s
      apply Subtype.ext
      apply hext
      · simp [((hmem s.val).1 s.2).1]
      · simp
    · intro u
      apply Units.ext
      simp
    · intro s
      change (φ s.val).2 = _
      rw [hφ]
  refine ⟨hn, hcopN, hgroup, ?_, hf, ?_⟩
  · obtain ⟨f, _⟩ := hf
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · intro T hT s hs
    rw [hmem]
    obtain ⟨t, _, ht, _⟩ := hT.2.2.2 s hs
    have h1 := congrArg φ (hT.2.2.1 s hs).1
    have h2 := congrArg φ ht
    rw [map_mul, he1] at h1 h2
    constructor
    · have := congrArg Prod.fst h1
      simpa using this.symm
    · have := congrArg Prod.snd h2
      simp only [Prod.snd_mul] at this
      exact IsUnit.of_mul_eq_one _ this

/-- x.grp.foundations.group-axioms.15.solution -/
theorem groupsInsideResidues :
    IsMulGroup ({2, 4, 6, 8} : Set (ZMod 10)) 6 ∧
    (∀ e : ZMod 10, e * e = e ↔ e = 0 ∨ e = 1 ∨ e = 5 ∨ e = 6) ∧
    (∀ p ∈ ([(0, {0}), (1, {1, 3, 7, 9}), (5, {5}), (6, {2, 4, 6, 8})] :
        List (ZMod 10 × Finset (ZMod 10))),
      IsMulGroup (p.2 : Set (ZMod 10)) p.1 ∧
        ∀ T : Set (ZMod 10), IsMulGroup T p.1 → T ⊆ (p.2 : Set (ZMod 10))) ∧
    (∀ (n : ℕ) [NeZero n] (e : ZMod n), e * e = e →
      let k := Nat.gcd n e.val;
      let m := Int.gcd n ((e.val : ℤ) - 1);
      let G : Set (ZMod n) := {s | k ∣ s.val ∧ Nat.Coprime s.val m};
      n = k * m ∧ Nat.Coprime k m ∧ IsMulGroup G e ∧ Nat.card G = m.totient ∧
        (∃ f : G ≃ (ZMod m)ˣ, ∀ s : G, ((f s : (ZMod m)ˣ) : ZMod m) = (s.val.val : ZMod m)) ∧
        (∀ T : Set (ZMod n), IsMulGroup T e → T ⊆ G)) ∧
    (∀ (n : ℕ) [NeZero n] (e f : ZMod n), e * e = e → f * f = f → e ≠ f →
      Disjoint
        {s : ZMod n | Nat.gcd n e.val ∣ s.val ∧ Nat.Coprime s.val (Int.gcd n ((e.val : ℤ) - 1))}
        {s : ZMod n | Nat.gcd n f.val ∣ s.val ∧ Nat.Coprime s.val (Int.gcd n ((f.val : ℤ) - 1))}) ∧
    (∀ s : ZMod 10, ∃ e : ZMod 10, e * e = e ∧
      s ∈ {s : ZMod 10 | Nat.gcd 10 e.val ∣ s.val ∧
        Nat.Coprime s.val (Int.gcd (10 : ℕ) ((e.val : ℤ) - 1))}) ∧
    (∀ e : ZMod 4, e * e = e →
      (2 : ZMod 4) ∉ {s : ZMod 4 | Nat.gcd 4 e.val ∣ s.val ∧
        Nat.Coprime s.val (Int.gcd (4 : ℕ) ((e.val : ℤ) - 1))}) := by
  refine ⟨?_, by decide, ?_, fun n _ e he => idempotentGroups n e he, ?_, ?_, ?_⟩
  · have := isMulGroup_coe ({2, 4, 6, 8} : Finset (ZMod 10)) 6 (by decide)
    simpa using this
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact ⟨isMulGroup_coe _ _ (by decide), fun T hT => largest_of_dec _ _ (by decide) T hT⟩
  · intro n _ e f he hf hef
    have h1 := (idempotentGroups n e he).2.2.1
    have h2 := (idempotentGroups n f hf).2.2.1
    rw [Set.disjoint_left]
    intro s hs hs'
    apply hef
    obtain ⟨t, _, ht, _⟩ := h1.2.2.2 s hs
    obtain ⟨u, _, hu, _⟩ := h2.2.2.2 s hs'
    have es : e * s = s := (h1.2.2.1 s hs).1
    have fs : f * s = s := (h2.2.2.1 s hs').1
    have a : e = f * e := by
      calc e = s * t := ht.symm
        _ = f * s * t := by rw [fs]
        _ = f * e := by rw [mul_assoc, ht]
    have b : f = e * f := by
      calc f = s * u := hu.symm
        _ = e * s * u := by rw [es]
        _ = e * f := by rw [mul_assoc, hu]
    exact a.trans ((mul_comm f e).trans b.symm)
  · simp only [Set.mem_ofPred_eq]; decide
  · simp only [Set.mem_ofPred_eq]; decide

/-! ### group-axioms.16 -/

/-- The binary operation `f` makes its set a group. -/
def IsGroupOp {X : Type*} (f : X → X → X) : Prop :=
  (∀ a b c, f (f a b) c = f a (f b c)) ∧
    ∃ e, (∀ a, f e a = a ∧ f a e = a) ∧ ∀ a, ∃ b, f a b = e ∧ f b a = e

/-- The operation of `G` carried to `Fin n` along a bijection. -/
def carry {n : ℕ} {G : Type*} [Mul G] (σ : Fin n ≃ G) : Fin n → Fin n → Fin n :=
  fun a b => σ.symm (σ a * σ b)

private lemma carry_isGroupOp {n : ℕ} {G : Type*} [Group G] (σ : Fin n ≃ G) :
    IsGroupOp (carry σ) := by
  refine ⟨fun a b c => by simp [carry, mul_assoc], σ.symm 1, fun a => by simp [carry], fun a => ?_⟩
  exact ⟨σ.symm (σ a)⁻¹, by simp [carry]⟩

/-- A copy of `Fin n` without its arithmetic, to carry a group operation. -/
structure Wrap (n : ℕ) where
  v : Fin n

instance (n : ℕ) : Finite (Wrap n) :=
  Finite.of_injective Wrap.v (fun a b h => by cases a; cases b; simpa using h)

/-- A group operation on `Fin n` is carried from any group isomorphic to the group it defines. -/
private lemma eq_carry {n : ℕ} (f : Fin n → Fin n → Fin n) (hf : IsGroupOp f) :
    ∃ (inst : Group (Wrap n)), Nat.card (Wrap n) = n ∧
      ∀ (G : Type) [Group G] (_ : @MulEquiv (Wrap n) G inst.toMul _),
      ∃ σ : Fin n ≃ G, f = carry σ := by
  obtain ⟨assoc, e, he, hinv⟩ := hf
  choose i hi using hinv
  let _ : Mul (Wrap n) := ⟨fun a b => ⟨f a.v b.v⟩⟩
  let _ : One (Wrap n) := ⟨⟨e⟩⟩
  let _ : Inv (Wrap n) := ⟨fun a => ⟨i a.v⟩⟩
  let inst : Group (Wrap n) :=
    Group.ofLeftAxioms
      (fun a b c : Wrap n => (congrArg Wrap.mk (assoc a.v b.v c.v) : a * b * c = a * (b * c)))
      (fun a : Wrap n => (congrArg Wrap.mk (he a.v).1 : 1 * a = a))
      (fun a : Wrap n => (congrArg Wrap.mk (hi a.v).2 : a⁻¹ * a = 1))
  let w : Fin n ≃ Wrap n := ⟨Wrap.mk, Wrap.v, fun _ => rfl, fun _ => rfl⟩
  refine ⟨inst, by rw [← Nat.card_congr w, Nat.card_fin], fun G _ φ => ?_⟩
  refine ⟨w.trans φ.toEquiv, ?_⟩
  funext a b
  change f a b = w.symm (φ.symm (φ (w a) * φ (w b)))
  rw [← map_mul, φ.symm_apply_apply]
  rfl

private lemma count_cyclic (n : ℕ) [NeZero n]
    (hc : ∀ (X : Type) [Group X], Nat.card X = n → IsCyclic X) :
    {f : Fin n → Fin n → Fin n | IsGroupOp f} =
      Set.range (fun σ : Fin n ≃ Multiplicative (ZMod n) => carry σ) := by
  ext f
  constructor
  · intro hf
    obtain ⟨inst, hw, h⟩ := eq_carry f hf
    have : IsCyclic (Wrap n) := hc _ hw
    have hcard : Nat.card (Wrap n) = Nat.card (Multiplicative (ZMod n)) := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hw]
    obtain ⟨σ, hσ⟩ := h _ (mulEquivOfCyclicCardEq hcard)
    exact ⟨σ, hσ.symm⟩
  · rintro ⟨σ, rfl⟩
    exact carry_isGroupOp σ

private lemma card_range {α β : Type*} [Fintype α] [DecidableEq β] (F : α → β) (k : ℕ)
    (h : (Finset.univ.image F).card = k) : Nat.card (Set.range F) = k := by
  rw [← h, Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_range]

private lemma card_carry {n : ℕ} (G : Type*) [Group G] [Finite G] (hn : Nat.card G = n) :
    Nat.card (Set.range (fun σ : Fin n ≃ G => carry σ)) * Nat.card (MulAut G) = n.factorial := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hfib : ∀ σ₀ : Fin n ≃ G,
      Nat.card {σ : Fin n ≃ G // carry σ = carry σ₀} = Nat.card (MulAut G) := by
    intro σ₀
    symm
    refine Nat.card_congr
      { toFun := fun α => ⟨σ₀.trans α.toEquiv, ?_⟩
        invFun := fun σ => { toEquiv := σ₀.symm.trans σ.val, map_mul' := ?_ }
        left_inv := ?_
        right_inv := ?_ }
    · funext a b
      simp only [carry, Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
        Equiv.symm_trans_apply]
      rw [← map_mul]
      congr 1
      exact α.symm_apply_apply _
    · intro x y
      have := congrFun (congrFun σ.2 (σ₀.symm x)) (σ₀.symm y)
      simp only [carry, Equiv.apply_symm_apply] at this
      have := congrArg σ.val this
      simpa using this.symm
    · intro α
      apply MulEquiv.ext
      intro x
      change α (σ₀ (σ₀.symm x)) = α x
      rw [σ₀.apply_symm_apply]
    · intro σ
      apply Subtype.ext
      apply Equiv.ext
      intro a
      change σ.val (σ₀.symm (σ₀ a)) = σ.val a
      rw [σ₀.symm_apply_apply]
  have e0 : Fin n ≃ G := (Finite.equivFinOfCardEq hn).symm
  have htot : Fintype.card (Fin n ≃ G) = n.factorial := by
    rw [Fintype.card_equiv e0, Fintype.card_fin]
  rw [← htot, Nat.card_eq_fintype_card (α := Set.range _), ← Set.toFinset_card,
    Set.toFinset_range, ← Finset.card_univ (α := Fin n ≃ G),
    Finset.card_eq_sum_card_image (fun σ : Fin n ≃ G => carry σ)]
  rw [Finset.sum_const_nat (m := Nat.card (MulAut G))]
  intro f hf
  obtain ⟨σ₀, _, rfl⟩ := Finset.mem_image.1 hf
  rw [← hfib σ₀, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma count_prime (p : ℕ) [Fact p.Prime] :
    Nat.card {f : Fin p → Fin p → Fin p | IsGroupOp f} * (p - 1) = p.factorial := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ (X : Type) [Group X], Nat.card X = p → IsCyclic X := fun X _ h =>
    isCyclic_of_prime_card (p := p) h
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have haut : Nat.card (MulAut (Multiplicative (ZMod p))) = p - 1 := by
    rw [IsCyclic.card_mulAut, hcard, Nat.totient_prime Fact.out]
  rw [count_cyclic p hc, ← haut]
  exact card_carry _ hcard

private lemma count_one : Nat.card {f : Fin 1 → Fin 1 → Fin 1 | IsGroupOp f} = 1 := by
  have h : {f : Fin 1 → Fin 1 → Fin 1 | IsGroupOp f} = {fun _ _ => 0} := by
    ext f
    constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro _
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, 0, fun _ => ⟨Subsingleton.elim _ _,
        Subsingleton.elim _ _⟩, fun _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  rw [h]
  simp

set_option maxRecDepth 20000 in
private lemma count_four : Nat.card {f : Fin 4 → Fin 4 → Fin 4 | IsGroupOp f} = 16 := by
  let Z := Multiplicative (ZMod 4)
  let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have h : {f : Fin 4 → Fin 4 → Fin 4 | IsGroupOp f} =
      Set.range (fun σ : Fin 4 ≃ Multiplicative (ZMod 4) => carry σ) ∪
      Set.range (fun σ : Fin 4 ≃ Multiplicative (ZMod 2) × Multiplicative (ZMod 2) => carry σ) := by
    ext f
    constructor
    · intro hf
      obtain ⟨inst, hw, h⟩ := eq_carry f hf
      by_cases hc : IsCyclic (Wrap 4)
      · have hcard : Nat.card (Wrap 4) = Nat.card (Multiplicative (ZMod 4)) := by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hw]
        obtain ⟨σ, hσ⟩ := h _ (mulEquivOfCyclicCardEq hcard)
        exact Or.inl ⟨σ, hσ.symm⟩
      · have : IsKleinFour (Wrap 4) :=
          { card_four := hw
            exponent_two := by
              have h2 : ∀ x : Wrap 4, x ^ 2 = 1 := by
                intro x
                have h1 : orderOf x ∣ 2 ^ 2 := by
                  have := orderOf_dvd_natCard x
                  rwa [hw] at this
                obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
                have : k ≠ 2 := by
                  intro h2
                  apply hc
                  apply isCyclic_of_orderOf_eq_card x
                  rw [hk', h2, hw]
                  rfl
                apply orderOf_dvd_iff_pow_eq_one.1
                rw [hk']
                exact pow_dvd_pow 2 (show k ≤ 1 by omega)
              have h3 := Monoid.exponent_dvd_of_forall_pow_eq_one h2
              rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h4 | h4
              · have := Monoid.exp_eq_one_iff.1 h4
                exact absurd (congrArg Wrap.v (Subsingleton.elim (⟨0⟩ : Wrap 4) ⟨1⟩)) (by decide)
              · exact h4 }
        have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
          { card_four := by
              rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
            exponent_two := by
              have h2 : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 := by
                decide
              have h3 := Monoid.exponent_dvd_of_forall_pow_eq_one h2
              rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h4 | h4
              · have := Monoid.exp_eq_one_iff.1 h4
                exact absurd (Subsingleton.elim
                  ((1, 1) : Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
                  (Multiplicative.ofAdd 1, 1)) (by decide)
              · exact h4 }
        obtain ⟨φ⟩ : Nonempty (Wrap 4 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
          IsKleinFour.nonempty_mulEquiv
        obtain ⟨σ, hσ⟩ := h _ φ
        exact Or.inr ⟨σ, hσ.symm⟩
    · rintro (⟨σ, rfl⟩ | ⟨σ, rfl⟩) <;> exact carry_isGroupOp σ
  have e1 : Fin 4 ≃ Multiplicative (ZMod 4) := Equiv.refl _
  have e2 : Fin 4 ≃ Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    (finProdFinEquiv (m := 2) (n := 2)).symm
  classical
  rw [h, Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_union,
    Set.toFinset_range, Set.toFinset_range]
  decide +kernel

/-- x.grp.foundations.group-axioms.16.solution -/
theorem countGroupOperations :
    Nat.card {f : Fin 1 → Fin 1 → Fin 1 | IsGroupOp f} = 1 ∧
    Nat.card {f : Fin 2 → Fin 2 → Fin 2 | IsGroupOp f} = 2 ∧
    Nat.card {f : Fin 3 → Fin 3 → Fin 3 | IsGroupOp f} = 3 ∧
    Nat.card {f : Fin 4 → Fin 4 → Fin 4 | IsGroupOp f} = 16 ∧
    Nat.card {f : Fin 5 → Fin 5 → Fin 5 | IsGroupOp f} = 30 ∧
    (∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G = n →
      Nat.card (Set.range (fun σ : Fin n ≃ G => carry σ)) * Nat.card (MulAut G) = n.factorial) ∧
    (Nat.card (MulAut (Multiplicative (ZMod 3))) = 2 ∧ Nat.factorial 3 / 2 = 3) ∧
    (Nat.card (MulAut (Multiplicative (ZMod 4))) = 2 ∧
      Nat.card (Set.range (fun σ : Fin 4 ≃ Multiplicative (ZMod 4) => carry σ)) = 12 ∧
      Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 2))) = 6 ∧
      Nat.card (Set.range (fun σ : Fin 4 ≃ Multiplicative (ZMod 2 × ZMod 2) => carry σ)) = 4 ∧
      12 + 4 = 16) ∧
    ((∀ (G : Type) [Group G], Nat.card G = 5 → IsCyclic G ∧ Nat.card (MulAut G) = 4) ∧
      Nat.factorial 5 / 4 = 30) := by
  have cyc : ∀ n : ℕ, [NeZero n] → Nat.card (MulAut (Multiplicative (ZMod n))) = n.totient := by
    intro n _
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have a3 : Nat.card (MulAut (Multiplicative (ZMod 3))) = 2 := by rw [cyc]; decide
  have a4 : Nat.card (MulAut (Multiplicative (ZMod 4))) = 2 := by rw [cyc]; decide
  have av : Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 2))) = 6 := by
    let E : MulAut (Multiplicative (ZMod 2 × ZMod 2)) ≃
        {σ : Equiv.Perm (Multiplicative (ZMod 2 × ZMod 2)) // ∀ a b, σ (a * b) = σ a * σ b} :=
      { toFun := fun f => ⟨f.toEquiv, fun a b => map_mul f a b⟩
        invFun := fun σ => { σ.1 with map_mul' := σ.2 }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card]
    decide
  have c4 := card_carry (n := 4) (Multiplicative (ZMod 4))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have cv := card_carry (n := 4) (Multiplicative (ZMod 2 × ZMod 2))
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod])
  have f4 : Nat.factorial 4 = 24 := rfl
  rw [a4, f4] at c4
  rw [av, f4] at cv
  have five : ∀ (G : Type) [Group G], Nat.card G = 5 → IsCyclic G ∧ Nat.card (MulAut G) = 4 := by
    intro G _ h
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : IsCyclic G := isCyclic_of_prime_card (p := 5) h
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    refine ⟨‹IsCyclic G›, ?_⟩
    rw [IsCyclic.card_mulAut, h]; decide
  have h2 := count_prime 2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 := count_prime 3
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 := count_prime 5
  have f2 : Nat.factorial 2 = 2 := rfl
  have f3 : Nat.factorial 3 = 6 := rfl
  have f5 : Nat.factorial 5 = 120 := rfl
  exact ⟨count_one, by omega, by omega, count_four, by omega,
    fun n G _ _ hn => card_carry G hn, ⟨a3, rfl⟩, ⟨a4, by omega, av, by omega, rfl⟩,
    five, rfl⟩

/-! ### mixed-sheet.01 -/

/-- The table of the exercise, with p q r s t u v w numbered 0 to 7. -/
def tab : Fin 8 → Fin 8 → Fin 8 :=
  ![![1, 3, 0, 2, 5, 6, 7, 4],
    ![3, 2, 1, 0, 6, 7, 4, 5],
    ![0, 1, 2, 3, 4, 5, 6, 7],
    ![2, 0, 3, 1, 7, 4, 5, 6],
    ![5, 6, 4, 7, 2, 0, 1, 3],
    ![6, 7, 5, 4, 0, 1, 3, 2],
    ![7, 4, 6, 5, 1, 3, 2, 0],
    ![4, 5, 7, 6, 3, 2, 0, 1]]

/-- The inverses read off the table. -/
def tabInv : Fin 8 → Fin 8 := ![3, 1, 2, 0, 4, 7, 6, 5]

/-- The group of the table. -/
def T := Fin 8

instance : Fintype T := inferInstanceAs (Fintype (Fin 8))
instance : DecidableEq T := inferInstanceAs (DecidableEq (Fin 8))
instance : Mul T := ⟨tab⟩
instance : One T := ⟨(2 : Fin 8)⟩
instance : Inv T := ⟨tabInv⟩

set_option maxRecDepth 20000 in
instance : Group T :=
  Group.ofLeftAxioms (show ∀ a b c : T, a * b * c = a * (b * c) by decide)
    (show ∀ a : T, 1 * a = a by decide) (show ∀ a : T, a⁻¹ * a = 1 by decide)

private def el (i : Fin 8) : T := i

set_option maxRecDepth 20000 in
/-- x.grp.foundations.mixed-sheet.01.solution -/
theorem tableGroup :
    (1 : T) = el 2 ∧
    (el 0)⁻¹ = el 3 ∧ (el 3)⁻¹ = el 0 ∧ (el 5)⁻¹ = el 7 ∧ (el 7)⁻¹ = el 5 ∧
    (el 1)⁻¹ = el 1 ∧ (el 2)⁻¹ = el 2 ∧ (el 4)⁻¹ = el 4 ∧ (el 6)⁻¹ = el 6 ∧
    orderOf (el 2) = 1 ∧ orderOf (el 1) = 2 ∧ orderOf (el 4) = 2 ∧ orderOf (el 6) = 2 ∧
    orderOf (el 0) = 4 ∧ orderOf (el 3) = 4 ∧ orderOf (el 5) = 4 ∧ orderOf (el 7) = 4 ∧
    (∀ x y : T, x * y = y * x) ∧ ¬ IsCyclic T ∧
    (∃ f : T ≃* (ZMod 15)ˣ,
      (f (el 2) : ZMod 15) = 1 ∧ (f (el 0) : ZMod 15) = 7 ∧ (f (el 1) : ZMod 15) = 4 ∧
      (f (el 3) : ZMod 15) = 13 ∧ (f (el 4) : ZMod 15) = 11 ∧ (f (el 5) : ZMod 15) = 2 ∧
      (f (el 6) : ZMod 15) = 14 ∧ (f (el 7) : ZMod 15) = 8) ∧
    ¬ Nonempty (T ≃* Multiplicative (ZMod 8)) ∧ ¬ Nonempty (T ≃* (ZMod 24)ˣ) ∧
    ¬ Nonempty (T ≃* DihedralGroup 4) := by
  have o2 : ∀ x : T, x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := fun x h h' =>
    orderOf_eq_prime h h'
  have o4 : ∀ x : T, x ^ 2 ≠ 1 → x ^ 4 = 1 → orderOf x = 4 := fun x h h' =>
    orderOf_eq_prime_pow (p := 2) (n := 1) h h'
  have h4 : ∀ x : T, x ^ 4 = 1 := by decide
  have comm : ∀ x y : T, x * y = y * x := by decide
  have ncyc : ¬ IsCyclic T := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have := orderOf_dvd_of_pow_eq_one (h4 g)
    rw [hg, Nat.card_eq_fintype_card] at this
    exact absurd this (by decide)
  have mk : ∀ k : ZMod 15, k.val.Coprime 15 → True := fun _ _ => trivial
  let g : T → (ZMod 15)ˣ := fun x =>
    (![ZMod.unitOfCoprime 7 (by decide), ZMod.unitOfCoprime 4 (by decide),
      ZMod.unitOfCoprime 1 (by decide), ZMod.unitOfCoprime 13 (by decide),
      ZMod.unitOfCoprime 11 (by decide), ZMod.unitOfCoprime 2 (by decide),
      ZMod.unitOfCoprime 14 (by decide), ZMod.unitOfCoprime 8 (by decide)] :
        Fin 8 → (ZMod 15)ˣ) x
  have gmul : ∀ x y : T, g (x * y) = g x * g y := by decide
  have gbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨by decide, by decide⟩
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, orderOf_one, o2 _ (by decide) (by decide), o2 _ (by decide) (by decide),
    o2 _ (by decide) (by decide), o4 _ (by decide) (h4 _), o4 _ (by decide) (h4 _),
    o4 _ (by decide) (h4 _), o4 _ (by decide) (h4 _), comm, ncyc,
    ⟨MulEquiv.ofBijective (MulHom.mk g gmul) gbij, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  · rintro ⟨φ⟩
    exact ncyc (isCyclic_of_surjective φ.symm φ.symm.surjective)
  · rintro ⟨φ⟩
    have h2 : ∀ u : (ZMod 24)ˣ, u ^ 2 = 1 := by decide
    have : (el 0) ^ 2 = 1 := by
      apply φ.injective
      rw [map_pow, map_one, h2]
    exact absurd this (by decide)
  · rintro ⟨φ⟩
    have h2 : ∀ a b : DihedralGroup 4, a * b = b * a := by
      intro a b
      have := congrArg φ (comm (φ.symm a) (φ.symm b))
      simpa using this
    exact absurd (h2 (.r 1) (.sr 0)) (by decide)

/-! ### mixed-sheet.02 -/

private lemma even_order_four (G : Type*) [Group G] [Finite G] :
    Nat.card {x : G | orderOf x = 4} ≠ 3 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro h
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h
  have h0 : ∑ _x ∈ ({x : G | orderOf x = 4} : Set G).toFinset, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => x⁻¹) (fun _ _ => by decide) ?_ ?_ ?_
    · intro x hx _ h'
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hx
      have h2 : x ^ 2 = 1 := by
        rw [pow_two]
        nth_rewrite 1 [← h']
        exact inv_mul_cancel x
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h2)
      omega
    · intro x hx
      simpa [orderOf_inv] using hx
    · intro x _
      exact inv_inv x
  rw [Finset.sum_const, h] at h0
  exact absurd h0 (by decide)

private lemma small_comm (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) (a b : G) :
    a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
    intro p hp hG
    have : Fact p.Prime := ⟨hp⟩
    have := isCyclic_of_prime_card hG
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with h1 | h1 | h1 | h1 | h1
  · have := (Nat.card_eq_one_iff_unique.1 h1).1
    exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two h1
  · exact cyc 3 Nat.prime_three h1
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G)
      (by rw [h1]; rfl)).is_comm.comm a b
  · exact cyc 5 Nat.prime_five h1

private lemma generators_iff (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {x : ZMod n | AddSubgroup.zmultiples x = ⊤} = n - 1 ↔ n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have h : {x : ZMod n | AddSubgroup.zmultiples x = ⊤} = {x : ZMod n | addOrderOf x = n} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, Nat.card_zmod]
  have hc : Nat.card {x : ZMod n | addOrderOf x = n} = n.totient := by
    classical
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_ofPred]
    exact IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n) (by rw [ZMod.card])
  rw [h, hc, Nat.totient_eq_iff_prime (by omega)]

private lemma lattice_iso :
    Nonempty (AddSubgroup (ZMod 20) ≃o AddSubgroup (ZMod 45)) := by
  have key : ∀ (n : ℕ) [NeZero n] (d : Fin 3 × Fin 2 → ZMod n),
      (∀ p q, (∃ k : ZMod n, k * d q = d p) ↔ q ≤ p) →
      (∀ g : ZMod n, ∃ p, (∃ k : ZMod n, k * d p = g) ∧ (∃ k : ZMod n, k * g = d p)) →
      ∃ e : (Fin 3 × Fin 2)ᵒᵈ ≃o AddSubgroup (ZMod n), True := by
    intro n _ d hle hsurj
    have mem : ∀ a b : ZMod n, a ∈ AddSubgroup.zmultiples b ↔ ∃ k : ZMod n, k * b = a := by
      intro a b
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by rw [zsmul_eq_mul]⟩
      · rintro ⟨k, rfl⟩
        obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
        exact ⟨j, by rw [zsmul_eq_mul]⟩
    let F : (Fin 3 × Fin 2)ᵒᵈ → AddSubgroup (ZMod n) :=
      fun p => AddSubgroup.zmultiples (d (OrderDual.ofDual p))
    have Fle : ∀ p q, F p ≤ F q ↔ p ≤ q := by
      intro p q
      simp only [F, AddSubgroup.zmultiples_le, mem, hle]
      rfl
    have Finj : Function.Injective F := fun p q h =>
      le_antisymm ((Fle p q).1 h.le) ((Fle q p).1 h.ge)
    have Fsurj : Function.Surjective F := by
      intro H
      obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
      obtain ⟨p, h1, h2⟩ := hsurj g
      refine ⟨OrderDual.toDual p, ?_⟩
      rw [← hg]
      apply le_antisymm
      · exact AddSubgroup.zmultiples_le.2 ((mem _ _).2 h2)
      · exact AddSubgroup.zmultiples_le.2 ((mem _ _).2 h1)
    exact ⟨{ toEquiv := Equiv.ofBijective F ⟨Finj, Fsurj⟩, map_rel_iff' := Fle _ _ }, trivial⟩
  obtain ⟨a, _⟩ := key 20 (fun p => 2 ^ p.1.val * 5 ^ p.2.val) (by decide) (by decide)
  obtain ⟨b, _⟩ := key 45 (fun p => 3 ^ p.1.val * 5 ^ p.2.val) (by decide +kernel)
    (by decide +kernel)
  exact ⟨a.symm.trans b⟩

/-- x.grp.foundations.mixed-sheet.02.solution -/
theorem trueOrFalse :
    (∀ (M : Type) [Monoid M], (∀ a : M, a * a = 1) →
      (∀ a : M, IsUnit a) ∧ ∀ a b : M, a * b = b * a) ∧
    (∀ (G : Type) [Group G] (g : G), orderOf g = 20 → orderOf (g ^ 8) = 5) ∧
    ((¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) =
        (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) ∪ AddSubgroup.zmultiples (6 : ℤ)) ∧
      AddSubgroup.zmultiples (4 : ℤ) ⊔ AddSubgroup.zmultiples (6 : ℤ)
        = AddSubgroup.zmultiples 2) ∧
    (∀ a b : ℚ, IsAddCyclic (AddSubgroup.closure ({a, b} : Set ℚ))) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card {x : G | orderOf x = 4} ≠ 3) ∧
    Nonempty ((ZMod 7)ˣ ≃* (ZMod 9)ˣ) ∧
    ((∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ → ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ a b : G, a * b = b * a)) ∧
    (∀ n : ℕ, 2 ≤ n →
      (Nat.card {x : ZMod n | AddSubgroup.zmultiples x = ⊤} = n - 1 ↔ n.Prime)) ∧
    ((∃ a b : Equiv.Perm ℤ, (∀ x, a x = -x) ∧ (∀ x, b x = 1 - x) ∧
        (∀ x, (a * b) x = x - 1) ∧ orderOf a = 2 ∧ orderOf b = 2 ∧ ¬ IsOfFinOrder (a * b) ∧
        Countable (Subgroup.closure ({a, b} : Set (Equiv.Perm ℤ))) ∧
        Infinite (Subgroup.closure ({a, b} : Set (Equiv.Perm ℤ)))) ∧
      (∀ (G : Type) [Group G] [Finite G] (x : G), IsOfFinOrder x)) ∧
    Nonempty (AddSubgroup (ZMod 20) ≃o AddSubgroup (ZMod 45)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, fun G _ _ => even_order_four G, ?_,
    ⟨?_, by decide, by rw [Nat.card_eq_fintype_card]; rfl, fun G _ _ h a b => small_comm G h a b⟩,
    fun n hn => generators_iff n hn, ⟨?_, fun G _ _ x => isOfFinOrder_of_finite x⟩, lattice_iso⟩
  · intro M _ h
    refine ⟨fun a => ⟨⟨a, a, h a, h a⟩, rfl⟩, fun a b => ?_⟩
    calc a * b = (b * b) * (a * b) * (a * a) := by rw [h a, h b, one_mul, mul_one]
      _ = b * ((b * a) * (b * a)) * a := by simp only [mul_assoc]
      _ = b * a := by rw [h (b * a), mul_one]
  · intro G _ g hg
    rw [orderOf_pow' g (by norm_num), hg]
    rfl
  · rintro ⟨H, hH⟩
    have h4 : (4 : ℤ) ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact Or.inl (AddSubgroup.mem_zmultiples _)
    have h6 : (6 : ℤ) ∈ H := by
      rw [← SetLike.mem_coe, hH]; exact Or.inr (AddSubgroup.mem_zmultiples _)
    have h10 := H.add_mem h4 h6
    rw [← SetLike.mem_coe, hH] at h10
    rcases h10 with h | h <;>
    · rw [SetLike.mem_coe, Int.mem_zmultiples_iff] at h
      omega
  · apply le_antisymm
    · apply sup_le <;> rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff] <;> norm_num
    · rw [AddSubgroup.zmultiples_le]
      have h : (2 : ℤ) = 6 + -4 := by norm_num
      rw [h]
      exact AddSubgroup.add_mem _
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
        (AddSubgroup.mem_sup_left (neg_mem (AddSubgroup.mem_zmultiples _)))
  · intro a b
    let c : ℚ := 1 / (a.den * b.den)
    have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
    have hle : AddSubgroup.closure ({a, b} : Set ℚ) ≤ AddSubgroup.zmultiples c := by
      rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · refine AddSubgroup.mem_zmultiples_iff.2 ⟨x.num * b.den, ?_⟩
        rw [zsmul_eq_mul]
        conv_rhs => rw [← Rat.num_div_den x]
        simp only [c]; push_cast; field_simp
      · refine AddSubgroup.mem_zmultiples_iff.2 ⟨x.num * a.den, ?_⟩
        rw [zsmul_eq_mul]
        conv_rhs => rw [← Rat.num_div_den x]
        simp only [c]; push_cast; field_simp
    exact isAddCyclic_of_injective (AddSubgroup.inclusion hle) (AddSubgroup.inclusion_injective hle)
  · have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
    have c9 : IsCyclic (ZMod 9)ˣ := by
      apply isCyclic_of_orderOf_eq_card (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 9))
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      have h6 : Nat.totient 9 = 2 * 3 := by decide
      rw [h6]
      refine (orderOf_eq_iff (by decide)).2 ⟨by decide, fun m hm hm0 => ?_⟩
      have : m < 6 := hm
      interval_cases m <;> decide
    refine ⟨mulEquivOfCyclicCardEq ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ZMod.card_units_eq_totient]
    decide
  · intro H hH a ha b hb
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
    have hd := H.card_subgroup_dvd_card
    rw [h6] at hd
    have hne : Nat.card H ≠ 6 := fun h =>
      hH (Subgroup.eq_top_of_card_eq H (h.trans h6.symm))
    have hle : Nat.card H ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have : Nat.card H ≤ 5 := by omega
    exact congrArg Subtype.val (small_comm H this ⟨a, ha⟩ ⟨b, hb⟩)
  · let a : Equiv.Perm ℤ := Equiv.neg ℤ
    let b : Equiv.Perm ℤ := Equiv.subLeft 1
    have a2 : a ^ 2 = 1 := by ext x; simp [a, pow_two]
    have b2 : b ^ 2 = 1 := by ext x; simp [b, pow_two]
    have a1 : a ≠ 1 := by
      intro h; have := Equiv.congr_fun h 1; simp [a] at this
    have b1 : b ≠ 1 := by
      intro h; have := Equiv.congr_fun h 0; simp [b] at this
    have hpow : ∀ (k : ℕ) (x : ℤ), ((a * b) ^ k) x = x - k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro x
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        simp [a, b]
        ring
    have inf : ¬ IsOfFinOrder (a * b) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨k, hk, h⟩
      have := Equiv.congr_fun h 0
      rw [hpow] at this
      simp at this
      omega
    have ha : ∀ x, a x = -x := fun x => by simp [a]
    have hb : ∀ x, b x = 1 - x := fun x => by simp [b]
    have hab : ∀ x, (a * b) x = x - 1 := fun x => by
      rw [Equiv.Perm.mul_apply, ha, hb]; ring
    refine ⟨a, b, ha, hb, hab, orderOf_eq_prime a2 a1, orderOf_eq_prime b2 b1, inf, ?_, ?_⟩
    · have hr : (FreeGroup.lift ![a, b]).range = Subgroup.closure ({a, b} : Set (Equiv.Perm ℤ)) := by
        rw [FreeGroup.range_lift_eq_closure]
        simp [Set.pair_comm]
      rw [← hr]
      exact (FreeGroup.lift ![a, b]).rangeRestrict_surjective.countable
    · by_contra h
      rw [not_infinite_iff_finite] at h
      have hm : a * b ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm ℤ)) :=
        mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
      have := isOfFinOrder_of_finite (⟨a * b, hm⟩ : Subgroup.closure ({a, b} : Set (Equiv.Perm ℤ)))
      exact inf (Submonoid.isOfFinOrder_coe.2 this)

/-! ### mixed-sheet.03 -/

private lemma card_ker (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] {d : ℕ}
    (hd : d ∣ Nat.card G) : Nat.card (powMonoidHom d : G →* G).ker = d := by
  rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]

private lemma eq_ker (G : Type*) [CommGroup G] [IsCyclic G] [Finite G] (H : Subgroup G) :
    H = (powMonoidHom (Nat.card H) : G →* G).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · intro x hx
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    have := pow_card_eq_one' (G := H) (x := ⟨x, hx⟩)
    exact congrArg Subtype.val this
  · rw [card_ker G H.card_subgroup_dvd_card]

private lemma count_subgroups (G : Type*) [CommGroup G] [IsCyclic G] [Finite G]
    (N : ℕ) (hN : Nat.card G = N) (hN0 : N ≠ 0) (P : Subgroup G → Prop) (Q : ℕ → Prop)
    [DecidablePred Q] (h : ∀ H : Subgroup G, P H ↔ Q (Nat.card H)) :
    Nat.card {H : Subgroup G | P H} = (N.divisors.filter Q).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun H => ⟨Nat.card H.val, ?_⟩) ⟨?_, ?_⟩)
  · rw [Finset.mem_filter, Nat.mem_divisors, ← hN]
    exact ⟨⟨H.val.card_subgroup_dvd_card, hN ▸ hN0⟩, (h _).1 H.2⟩
  · rintro ⟨H, _⟩ ⟨K, _⟩ hHK
    have e : Nat.card H = Nat.card K := congrArg Subtype.val hHK
    apply Subtype.ext
    change H = K
    rw [eq_ker G H, eq_ker G K, e]
  · rintro ⟨d, hd⟩
    rw [Finset.mem_filter, Nat.mem_divisors, ← hN] at hd
    have hc := card_ker G hd.1.1
    refine ⟨⟨(powMonoidHom d : G →* G).ker, (h _).2 (by rw [hc]; exact hd.2)⟩, Subtype.ext hc⟩

/-- x.grp.foundations.mixed-sheet.03.solution -/
theorem cyclicOfOrderThousand (G : Type*) [Group G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hc : Nat.card G = 1000) :
    Nat.card {x : G | x ^ 50 = 1 ∧ x ^ 20 ≠ 1} = 40 ∧
    Nat.card {x : G | orderOf x = 40} = 16 ∧
    Nat.card (Subgroup G) = 16 ∧
    Nat.card {H : Subgroup G | g ^ 48 ∈ H} = 4 := by
  have : IsCyclic G := ⟨⟨g, hg⟩⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let _ : CommGroup G := IsCyclic.commGroup
  have hog : orderOf g = 1000 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k50 : Nat.card (powMonoidHom 50 : G →* G).ker = 50 := card_ker G (by rw [hc]; norm_num)
    have k10 : Nat.card (powMonoidHom 10 : G →* G).ker = 10 := card_ker G (by rw [hc]; norm_num)
    have hset : {x : G | x ^ 50 = 1 ∧ x ^ 20 ≠ 1} =
        ((powMonoidHom 50 : G →* G).ker : Set G) \ ((powMonoidHom 10 : G →* G).ker : Set G) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, MonoidHom.mem_ker,
        powMonoidHom_apply]
      refine and_congr_right fun h50 => not_congr ?_
      simp only [← orderOf_dvd_iff_pow_eq_one] at h50 ⊢
      constructor
      · intro h20
        exact (Nat.dvd_gcd h50 h20 : orderOf x ∣ Nat.gcd 50 20)
      · intro h10
        exact h10.trans (by norm_num)
    have hsub : ((powMonoidHom 10 : G →* G).ker : Set G) ⊆ (powMonoidHom 50 : G →* G).ker := by
      intro x hx
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
      rw [show 50 = 10 * 5 from rfl, pow_mul, hx, one_pow]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_sdiff hsub]
    change Nat.card (powMonoidHom 50 : G →* G).ker - Nat.card (powMonoidHom 10 : G →* G).ker = 40
    omega
  · classical
    have : Fintype G := Fintype.ofFinite G
    have hcf : Fintype.card G = 1000 := by rw [← Nat.card_eq_fintype_card, hc]
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_ofPred,
      IsCyclic.card_orderOf_eq_totient (α := G) (by rw [hcf]; norm_num)]
    decide
  · have h := count_subgroups G 1000 hc (by norm_num) (fun _ => True) (fun _ => True)
      (fun _ => Iff.rfl)
    rw [Set.ofPred_true, Nat.card_congr (Equiv.Set.univ _)] at h
    rw [h]
    decide +kernel
  · have ho : orderOf (g ^ 48) = 125 := by
      rw [orderOf_pow' g (by norm_num), hog]
      rfl
    have h := count_subgroups G 1000 hc (by norm_num) (fun H => g ^ 48 ∈ H) (fun d => 125 ∣ d)
      (by
        intro H
        constructor
        · intro hm
          have := orderOf_dvd_natCard (⟨_, hm⟩ : H)
          rw [Subgroup.orderOf_mk, ho] at this
          exact this
        · intro hd
          rw [eq_ker G H, MonoidHom.mem_ker, powMonoidHom_apply]
          exact orderOf_dvd_iff_pow_eq_one.1 (ho ▸ hd))
    rw [h]
    decide +kernel

/-! ### mixed-sheet.04 -/

/-- x.grp.foundations.mixed-sheet.04.solution -/
theorem wrongCancellation :
    (∀ (G : Type) [Group G] (a b c : G), a * b = c * a →
      a⁻¹ * (a * b) = a⁻¹ * (c * a) ∧ a⁻¹ * (a * b) = b ∧ b = a⁻¹ * c * a ∧
        (b = c ↔ a * c = c * a)) ∧
    (∀ (G : Type) [Group G] (a b c : G), (a * b = a * c → b = c) ∧ (b * a = c * a → b = c)) ∧
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
     let b : Equiv.Perm (Fin 3) := finRotate 3;
     let c : Equiv.Perm (Fin 3) := (finRotate 3)⁻¹;
     c = a * b * a⁻¹ ∧ c * a = a * b ∧ b ≠ c ∧ a⁻¹ * (c * a) ≠ c) := by
  refine ⟨?_, ?_, by decide⟩
  · intro G _ a b c h
    have hb : b = a⁻¹ * c * a := by rw [mul_assoc, ← h, inv_mul_cancel_left]
    refine ⟨by rw [h], inv_mul_cancel_left a b, hb, ?_⟩
    constructor
    · intro hbc
      rw [hbc] at h
      exact h
    · intro hc
      rw [hb, mul_assoc, ← hc, inv_mul_cancel_left]
  · intro G _ a b c
    exact ⟨mul_left_cancel, mul_right_cancel⟩

/-! ### mixed-sheet.06 -/

set_option maxRecDepth 20000 in
/-- x.grp.foundations.mixed-sheet.06.solution -/
theorem factorialsAndProducts :
    Nat.factorial 26 % 29 = 14 ∧
    ((∏ u : (ZMod 18)ˣ, u : (ZMod 18)ˣ) : ZMod 18) = 17 ∧
    ((∏ u : (ZMod 21)ˣ, u : (ZMod 21)ˣ) : ZMod 21) = 1 ∧
    (∑ x : ZMod 10, x) = 5 ∧ (∑ x : ZMod 15, x) = 0 ∧
    (∏ x ∈ Finset.univ.image (fun u : (ZMod 13)ˣ => u ^ 2), (x : (ZMod 13)ˣ) : (ZMod 13)ˣ).val
      = 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide,
    by decide +kernel⟩

/-! ### mixed-sheet.07 -/

private lemma mem90 (a b : ZMod 90) :
    a ∈ AddSubgroup.zmultiples b ↔ ∃ k : ZMod 90, k * b = a := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zsmul_eq_mul]⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
    exact ⟨j, by rw [zsmul_eq_mul]⟩

private lemma le90 (a b : ZMod 90) :
    AddSubgroup.zmultiples a ≤ AddSubgroup.zmultiples b ↔ ∃ k : ZMod 90, k * b = a := by
  rw [AddSubgroup.zmultiples_le, mem90]

private lemma card90 (d : ℕ) :
    Nat.card (AddSubgroup.zmultiples (d : ZMod 90)) = 90 / Nat.gcd 90 d := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by norm_num)]

/-- x.grp.foundations.mixed-sheet.07.solution -/
theorem subgroupsOfZNinety :
    let A := AddSubgroup.zmultiples (12 : ZMod 90);
    let B := AddSubgroup.zmultiples (50 : ZMod 90);
    Nat.card A = 15 ∧ Nat.card B = 9 ∧
    A ⊔ B = AddSubgroup.zmultiples 2 ∧ Nat.card (AddSubgroup.zmultiples (2 : ZMod 90)) = 45 ∧
    A ⊓ B = AddSubgroup.zmultiples 30 ∧ Nat.card (AddSubgroup.zmultiples (30 : ZMod 90)) = 3 ∧
    Nat.card (AddSubgroup (ZMod 90)) = 12 ∧
    Nat.card {H : AddSubgroup (ZMod 90) | A ⊓ B ≤ H} = 8 ∧
    (∀ H : AddSubgroup (ZMod 90), IsCoatom H ↔
      H = AddSubgroup.zmultiples 2 ∨ H = AddSubgroup.zmultiples 3 ∨
        H = AddSubgroup.zmultiples 5) ∧
    Nat.card (AddSubgroup.zmultiples (3 : ZMod 90)) = 30 ∧
    Nat.card (AddSubgroup.zmultiples (5 : ZMod 90)) = 18 := by
  intro A B
  have hsup : A ⊔ B = AddSubgroup.zmultiples 2 := by
    apply le_antisymm
    · exact sup_le ((le90 _ _).2 (by decide)) ((le90 _ _).2 (by decide))
    · rw [AddSubgroup.zmultiples_le]
      have h : (2 : ZMod 90) = 50 + (-4 : ℤ) • (12 : ZMod 90) := by decide
      rw [h]
      exact AddSubgroup.add_mem _
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
        (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _))
  have hinf : A ⊓ B = AddSubgroup.zmultiples 30 := by
    ext x
    simp only [A, B, AddSubgroup.mem_inf, mem90]
    revert x
    decide +kernel
  let D : List (ZMod 90) := [1, 2, 3, 5, 6, 9, 10, 15, 18, 30, 45, 0]
  let S : Fin 12 → AddSubgroup (ZMod 90) := fun i => AddSubgroup.zmultiples (D.get i)
  have Sinj : Function.Injective S := by
    intro i j h
    have h1 := (le90 _ _).1 h.le
    have h2 := (le90 _ _).1 h.ge
    have : ∀ i j : Fin 12, (∃ k : ZMod 90, k * D.get j = D.get i) →
        (∃ k : ZMod 90, k * D.get i = D.get j) → i = j := by decide +kernel
    exact this i j h1 h2
  have Ssurj : Function.Surjective S := by
    intro H
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
    have : ∀ g : ZMod 90, ∃ i : Fin 12, (∃ k : ZMod 90, k * D.get i = g) ∧
        (∃ k : ZMod 90, k * g = D.get i) := by decide +kernel
    obtain ⟨i, h1, h2⟩ := this g
    refine ⟨i, ?_⟩
    rw [← hg]
    exact le_antisymm ((le90 _ _).2 h2) ((le90 _ _).2 h1)
  let e : Fin 12 ≃ AddSubgroup (ZMod 90) := Equiv.ofBijective S ⟨Sinj, Ssurj⟩
  have c : ∀ d : ℕ, ∀ r : ℕ, 90 / Nat.gcd 90 d = r →
      Nat.card (AddSubgroup.zmultiples (d : ZMod 90)) = r := fun d r h => (card90 d).trans h
  refine ⟨c 12 15 (by decide), c 50 9 (by decide), hsup, c 2 45 (by decide), hinf,
    c 30 3 (by decide), ?_, ?_, ?_, c 3 30 (by decide), c 5 18 (by decide)⟩
  · rw [← Nat.card_congr e, Nat.card_fin]
  · rw [hinf]
    have : {i : Fin 12 | AddSubgroup.zmultiples (30 : ZMod 90) ≤ S i} =
        {i : Fin 12 | ∃ k : ZMod 90, k * D.get i = 30} := by
      ext i; exact le90 _ _
    change Nat.card {H : AddSubgroup (ZMod 90) // AddSubgroup.zmultiples (30 : ZMod 90) ≤ H} = 8
    rw [← Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := fun H =>
      AddSubgroup.zmultiples (30 : ZMod 90) ≤ H) e)]
    change Nat.card {i : Fin 12 | AddSubgroup.zmultiples (30 : ZMod 90) ≤ S i} = 8
    rw [this, Nat.card_eq_fintype_card]
    decide +kernel
  · have top : (⊤ : AddSubgroup (ZMod 90)) = S 0 := by
      symm
      rw [eq_top_iff]
      intro x _
      exact (mem90 _ _).2 ⟨x, mul_one x⟩
    have key : ∀ i : Fin 12, IsCoatom (S i) ↔ i = 1 ∨ i = 2 ∨ i = 3 := by
      intro i
      have h1 : IsCoatom (S i) ↔ i ≠ 0 ∧ ∀ j : Fin 12,
          ((∃ k : ZMod 90, k * D.get j = D.get i) ∧
            ¬ (∃ k : ZMod 90, k * D.get i = D.get j)) → j = 0 := by
        constructor
        · rintro ⟨hne, hmax⟩
          refine ⟨fun h => hne (by rw [h, top]), fun j hj => ?_⟩
          have hlt : S i < S j := lt_of_le_not_ge ((le90 _ _).2 hj.1)
            (fun h => hj.2 ((le90 _ _).1 h))
          exact Sinj ((hmax _ hlt).trans top)
        · rintro ⟨hne, hmax⟩
          refine ⟨fun h => hne (Sinj (h.trans top)), fun K hK => ?_⟩
          obtain ⟨j, rfl⟩ := Ssurj K
          have := hmax j ⟨(le90 _ _).1 hK.le, fun h => hK.not_ge ((le90 _ _).2 h)⟩
          rw [this, top]
      rw [h1]
      clear h1
      revert i
      decide +kernel
    intro H
    obtain ⟨i, rfl⟩ := Ssurj H
    rw [key]
    change _ ↔ S i = S 1 ∨ S i = S 2 ∨ S i = S 3
    rw [Sinj.eq_iff, Sinj.eq_iff, Sinj.eq_iff]

/-! ### mixed-sheet.08 -/

/-- The operation of the exercise. -/
def star (x y : ℤ) : ℤ := x + (((-1 : ℤˣ) ^ x : ℤˣ) : ℤ) * y

private lemma star_even {x : ℤ} (h : Even x) (y : ℤ) : star x y = x + y := by
  simp [star, h.neg_one_zpow]

private lemma star_odd {x : ℤ} (h : Odd x) (y : ℤ) : star x y = x - y := by
  simp [star, h.neg_one_zpow, sub_eq_add_neg]

/-- The integers carrying the operation. -/
def W := ℤ

private def starInv (x : ℤ) : ℤ := if Even x then -x else x

private lemma star_assoc (x y z : ℤ) : star (star x y) z = star x (star y z) := by
  rcases Int.even_or_odd x with hx | hx <;> rcases Int.even_or_odd y with hy | hy
  · rw [star_even hx, star_even (hx.add hy), star_even hx, star_even hy, add_assoc]
  · rw [star_even hx, star_odd (hx.add_odd hy), star_even hx, star_odd hy]; ring
  · rw [star_odd hx, star_odd (hx.sub_even hy), star_odd hx, star_even hy]; ring
  · rw [star_odd hx, star_even (hx.sub_odd hy), star_odd hx, star_odd hy]; ring

private lemma star_inv (x : ℤ) : star (starInv x) x = 0 := by
  unfold starInv
  split_ifs with h
  · rw [star_even h.neg]; ring
  · rw [star_odd (Int.not_even_iff_odd.1 h)]; ring

instance : Mul W := ⟨star⟩
instance : One W := ⟨(0 : ℤ)⟩
instance : Inv W := ⟨starInv⟩

instance : Group W :=
  Group.ofLeftAxioms (show ∀ a b c : W, a * b * c = a * (b * c) from star_assoc)
    (fun x : W => (star_even (x := 0) Even.zero x).trans (zero_add (M := ℤ) x))
    (show ∀ a : W, a⁻¹ * a = 1 from star_inv)

private def w (x : ℤ) : W := x

/-- x.grp.foundations.mixed-sheet.08.solution -/
theorem signedAddition :
    (∀ x y : ℤ, w x * w y = w (x + (((-1 : ℤˣ) ^ x : ℤˣ) : ℤ) * y)) ∧
    (1 : W) = w 0 ∧
    (∀ x : ℤ, Even x → (w x)⁻¹ = w (-x)) ∧ (∀ x : ℤ, Odd x → (w x)⁻¹ = w x) ∧
    (¬ ∀ a b : W, a * b = b * a) ∧
    orderOf (w 0) = 1 ∧ (∀ x : ℤ, Odd x → orderOf (w x) = 2) ∧
    (∀ x : ℤ, Even x → x ≠ 0 → orderOf (w x) = 0) ∧
    (¬ ∃ H : Subgroup W, (H : Set W) = {a | IsOfFinOrder a}) ∧
    Subgroup.closure ({w 1, w 3} : Set W) = ⊤ := by
  have mul_def : ∀ x y : ℤ, w x * w y = w (star x y) := fun _ _ => rfl
  have one_def : (1 : W) = w 0 := rfl
  have inv_def : ∀ x : ℤ, (w x)⁻¹ = w (starInv x) := fun _ => rfl
  have inv_even : ∀ x : ℤ, Even x → (w x)⁻¹ = w (-x) := by
    intro x h; rw [inv_def, starInv, ite_eq_left h]
  have inv_odd : ∀ x : ℤ, Odd x → (w x)⁻¹ = w x := by
    intro x h; rw [inv_def, starInv, ite_eq_right (Int.not_even_iff_odd.2 h)]
  have pow_even : ∀ x : ℤ, Even x → ∀ k : ℕ, (w x) ^ k = w (k * x) := by
    intro x hx k
    induction k with
    | zero => rw [pow_zero, one_def]; simp
    | succ k ih =>
      rw [pow_succ, ih, mul_def, star_even (hx.mul_left _)]
      congr 1; push_cast; ring
  have ord_odd : ∀ x : ℤ, Odd x → orderOf (w x) = 2 := by
    intro x hx
    apply orderOf_eq_prime
    · rw [pow_two, mul_def, star_odd hx, sub_self, one_def]
    · intro h
      have : x = 0 := h
      rw [this] at hx
      exact Int.not_odd_zero hx
  have ord_even : ∀ x : ℤ, Even x → x ≠ 0 → orderOf (w x) = 0 := by
    intro x hx hx0
    rw [orderOf_eq_zero_iff']
    intro k hk h
    rw [pow_even x hx] at h
    have : (k : ℤ) * x = 0 := h
    rcases mul_eq_zero.1 this with h1 | h1
    · omega
    · exact hx0 h1
  refine ⟨mul_def, rfl, inv_even, inv_odd, ?_, by rw [← one_def, orderOf_one], ord_odd, ord_even,
    ?_, ?_⟩
  · intro h
    have := h (w 1) (w 2)
    rw [mul_def, mul_def, star_odd odd_one, star_even even_two] at this
    have : (1 : ℤ) - 2 = 2 + 1 := this
    omega
  · rintro ⟨H, hH⟩
    have h1 : w 1 ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact orderOf_pos_iff.1 (by rw [ord_odd 1 odd_one]; norm_num)
    have h3 : w 3 ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact orderOf_pos_iff.1 (by rw [ord_odd 3 (by decide)]; norm_num)
    have := H.mul_mem h1 h3
    rw [mul_def, star_odd odd_one, ← SetLike.mem_coe, hH] at this
    have h2 := orderOf_pos_iff.2 this
    rw [ord_even _ (by decide) (by norm_num)] at h2
    exact lt_irrefl _ h2
  · rw [eq_top_iff]
    intro a _
    set K := Subgroup.closure ({w 1, w 3} : Set W) with hK
    have h1 : w 1 ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
    have h3 : w 3 ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h2 : w 2 ∈ K := by
      have := K.mul_mem h3 h1
      rwa [mul_def, star_odd (by decide)] at this
    have heven : ∀ m : ℤ, Even m → w m ∈ K := by
      rintro m ⟨j, rfl⟩
      have hp : ∀ k : ℕ, w (k * 2) ∈ K := fun k => pow_even 2 even_two k ▸ K.pow_mem h2 k
      rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
      · have := hp k
        rwa [mul_two] at this
      · have := K.inv_mem (hp k)
        rw [inv_even _ (by exact even_two.mul_left _), mul_two, neg_add] at this
        exact this
    have all : ∀ m : ℤ, w m ∈ K := by
      intro m
      rcases Int.even_or_odd m with ha | ha
      · exact heven m ha
      · have he : Even (m - 1) := ha.sub_odd odd_one
        have := K.mul_mem (heven _ he) h1
        rw [mul_def, star_even he, sub_add_cancel] at this
        exact this
    exact all a

/-! ### mixed-sheet.09 -/

private lemma card_gen (G : Type*) [Group G] [Finite G] (H : Subgroup G) [IsCyclic H] (d : ℕ)
    (hd : Nat.card H = d) :
    Nat.card {x : G // Subgroup.zpowers x = H} = d.totient := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have e : {x : G // Subgroup.zpowers x = H} ≃ {y : H // orderOf y = d} :=
    { toFun := fun x => ⟨⟨x.val, by
          have := Subgroup.mem_zpowers x.val
          rwa [x.2] at this⟩, by
        rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, x.2, hd]⟩
      invFun := fun y => ⟨y.val.val, by
        apply Subgroup.eq_of_le_of_card_ge
        · exact Subgroup.zpowers_le.2 y.val.2
        · rw [Nat.card_zpowers, Subgroup.orderOf_coe, y.2, hd]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (α := H) (by rw [← Nat.card_eq_fintype_card, hd])

private lemma order_count (G : Type*) [Group G] [Finite G] (d : ℕ) :
    Nat.card {x : G // orderOf x = d} =
      d.totient * Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  let f : {x : G // orderOf x = d} → {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    fun x => ⟨Subgroup.zpowers x.val, inferInstance, by rw [Nat.card_zpowers, x.2]⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  have h : ∀ H, Nat.card {x // f x = H} = d.totient := by
    rintro ⟨H, hc, hd⟩
    have := hc
    rw [← card_gen G H d hd]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.2⟩
        invFun := fun x => ⟨⟨x.val, by rw [← Nat.card_zpowers, x.2, hd]⟩, Subtype.ext x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [Finset.sum_congr rfl (fun H _ => h H), Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

/-- x.grp.foundations.mixed-sheet.09.solution -/
theorem atMostOneSubgroupOfEachOrder :
    (∀ (G : Type) [Group G] [Finite G],
      (∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K) →
      let n := Nat.card G;
      let N : ℕ → ℕ := fun d => Nat.card {x : G // orderOf x = d};
      let c : ℕ → ℕ := fun d => Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d};
      (∀ d, N d = d.totient * c d) ∧
      (∀ d, c d ≤ 1 ∧ N d ≤ d.totient) ∧
      (n = ∑ d ∈ n.divisors, N d) ∧
      (∀ d ∈ n.divisors, N d = d.totient ∧ c d = 1) ∧
      (N n = n.totient ∧ 1 ≤ N n) ∧
      IsCyclic G) ∧
    (∀ d : ℕ, 3 ≤ d → 1 < d.totient) ∧
    ((∀ H K : Subgroup (Multiplicative (ZMod 3)), Nat.card H = Nat.card K → H = K) ∧
      Nat.card {x : Multiplicative (ZMod 3) // orderOf x = 3} = 2) := by
  have main : ∀ (G : Type) [Group G] [Finite G],
      (∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K) →
      let n := Nat.card G;
      let N : ℕ → ℕ := fun d => Nat.card {x : G // orderOf x = d};
      let c : ℕ → ℕ := fun d => Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d};
      (∀ d, N d = d.totient * c d) ∧
      (∀ d, c d ≤ 1 ∧ N d ≤ d.totient) ∧
      (n = ∑ d ∈ n.divisors, N d) ∧
      (∀ d ∈ n.divisors, N d = d.totient ∧ c d = 1) ∧
      (N n = n.totient ∧ 1 ≤ N n) ∧
      IsCyclic G := by
    intro G _ _ h n N c
    classical
    have : Fintype G := Fintype.ofFinite G
    have E : ∀ d, N d = d.totient * c d := fun d => order_count G d
    have B : ∀ d, c d ≤ 1 ∧ N d ≤ d.totient := by
      intro d
      have h1 : c d ≤ 1 := by
        have : Subsingleton {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
          ⟨fun a b => Subtype.ext (h _ _ (a.2.2.trans b.2.2.symm))⟩
        exact Finite.card_le_one_iff_subsingleton.2 this
      refine ⟨h1, ?_⟩
      rw [E]
      exact (Nat.mul_le_mul_left _ h1).trans (mul_one _).le
    have hn : n ≠ 0 := Nat.card_pos.ne'
    have H' : n = ∑ d ∈ n.divisors, N d := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
        (t := n.divisors) (f := orderOf)
        (fun x _ => Nat.mem_divisors.2 ⟨orderOf_dvd_natCard x, hn⟩)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
      refine h1.trans (Finset.sum_congr rfl fun d _ => ?_)
      simp only [N]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have A : ∀ d ∈ n.divisors, N d = d.totient := by
      have hsum : ∑ d ∈ n.divisors, N d = ∑ d ∈ n.divisors, d.totient := by
        rw [← H', Nat.sum_totient]
      exact (Finset.sum_eq_sum_iff_of_le (fun d _ => (B d).2)).1 hsum
    have Gn : N n = n.totient := A n (Nat.mem_divisors_self n hn)
    have pos : 1 ≤ N n := Gn ▸ Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)
    refine ⟨E, B, H', ?_, ⟨Gn, pos⟩, ?_⟩
    · intro d hd
      refine ⟨A d hd, ?_⟩
      have h1 := A d hd
      rw [E] at h1
      have h2 : 0 < d.totient := Nat.totient_pos.2 (Nat.pos_of_mem_divisors hd)
      exact Nat.eq_of_mul_eq_mul_left h2 (h1.trans (mul_one _).symm)
    · have : Nonempty {x : G // orderOf x = n} := (Finite.card_pos_iff.1 pos)
      obtain ⟨x, hx⟩ := this
      exact isCyclic_of_orderOf_eq_card x hx
  have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have uniq : ∀ H K : Subgroup (Multiplicative (ZMod 3)), Nat.card H = Nat.card K → H = K := by
    intro H K hHK
    have : Fact (Nat.card (Multiplicative (ZMod 3))).Prime := ⟨by rw [h3]; exact Nat.prime_three⟩
    rcases H.eq_bot_or_eq_top_of_prime_card with rfl | rfl <;>
      rcases K.eq_bot_or_eq_top_of_prime_card with rfl | rfl
    · rfl
    · rw [Subgroup.card_bot, Subgroup.card_top, h3] at hHK; omega
    · rw [Subgroup.card_bot, Subgroup.card_top, h3] at hHK; omega
    · rfl
  refine ⟨main, ?_, uniq, ?_⟩
  · intro d hd
    have h1 := Nat.totient_even (show 2 < d by omega)
    have h2 : 0 < d.totient := Nat.totient_pos.2 (by omega)
    obtain ⟨k, hk⟩ := h1
    omega
  · have := ((main _ uniq).2.2.2.1 3 (by rw [h3]; decide)).1
    change Nat.card {x : Multiplicative (ZMod 3) // orderOf x = 3} = Nat.totient 3 at this
    rw [this]
    decide

end Arche.Lessons.Sol.L1.B22
