import Mathlib

/-! Certificate of `x.grp.homs.automorphisms.05.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.AutomorphismsOfD5

/-!
# Exercise 42

The dihedral group `D_5 = DihedralGroup 5`, its automorphisms, and the error in the
suggested argument that every automorphism is inner.
-/

namespace Exercise42

abbrev D := DihedralGroup 5
abbrev r (i : ZMod 5) : D := DihedralGroup.r i
abbrev s : D := DihedralGroup.sr 0

/-! ## Basic lemmas about the dihedral group -/

lemma r_mul_s (a : ZMod 5) : r a * s = DihedralGroup.sr (-a) := by
  simp [r, s]

lemma r_mul_s_inj {a b : ZMod 5} (h : r a * s = r b * s) : a = b := by
  have h' : DihedralGroup.sr (-a) = DihedralGroup.sr (-b) := by
    simpa [r, s] using h
  have h'' : -a = -b := DihedralGroup.sr.inj h'
  exact neg_injective h''

lemma sr_not_commute_r (a : ZMod 5) : ¬ Commute (r a * s) (r 1) := by
  intro h
  have h' : DihedralGroup.sr (1 - a) = DihedralGroup.sr (-(1 + a)) := by
    simpa [r, s, mul_assoc, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.eq
  have h2 : (1 : ZMod 5) - a = -(1 + a) := DihedralGroup.sr.inj h'
  have hzero : (2 : ZMod 5) = 0 := by
    linear_combination h2
  exact absurd hzero (by decide)

lemma s_conj_r (k : ZMod 5) : s * r k * s⁻¹ = r (-k) := by
  simp [r, s]

lemma two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by
  intro h
  have hval : (2 : ZMod 5).val = (0 : ZMod 5).val := by rw [h]
  rw [ZMod.val_two_eq_two_mod, ZMod.val_zero] at hval
  norm_num at hval

lemma natCast_ne_zero_zmod5 {n : ℕ} (h0 : n ≠ 0) (h5 : n < 5) :
    (n : ZMod 5) ≠ 0 := by
  intro h
  have hv : ((n : ZMod 5)).val = 0 := by rw [h]; rfl
  rw [ZMod.val_natCast_of_lt h5] at hv
  exact h0 hv

lemma one_ne_zero_zmod5 : (1 : ZMod 5) ≠ 0 := by
  simpa using natCast_ne_zero_zmod5 (n := 1) (by norm_num) (by norm_num)

lemma three_ne_zero_zmod5 : (3 : ZMod 5) ≠ 0 := by
  simpa using natCast_ne_zero_zmod5 (n := 3) (by norm_num) (by norm_num)

lemma four_ne_zero_zmod5 : (4 : ZMod 5) ≠ 0 := by
  simpa using natCast_ne_zero_zmod5 (n := 4) (by norm_num) (by norm_num)

lemma zmod5_ne_zero_iff (i : ZMod 5) :
    i ≠ 0 ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  constructor
  · intro hi
    have hlt : i.val < 5 := ZMod.val_lt i
    have hne : i.val ≠ 0 := fun h => hi ((ZMod.val_eq_zero i).mp h)
    have hcases : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    have hcast : ((i.val : ℕ) : ZMod 5) = i := ZMod.natCast_zmod_val i
    rcases hcases with h | h | h | h
    · left; rw [h] at hcast; exact hcast.symm
    · right; left; rw [h] at hcast; exact hcast.symm
    · right; right; left; rw [h] at hcast; exact hcast.symm
    · right; right; right; rw [h] at hcast; exact hcast.symm
  · rintro (h | h | h | h) hzero
    · rw [h] at hzero; exact one_ne_zero_zmod5 hzero
    · rw [h] at hzero; exact two_ne_zero_zmod5 hzero
    · rw [h] at hzero; exact three_ne_zero_zmod5 hzero
    · rw [h] at hzero; exact four_ne_zero_zmod5 hzero

lemma rot_not_commute_s (k : ZMod 5) (hk : k ≠ 0) : ¬ Commute (r k) s := by
  intro h
  have h' : DihedralGroup.sr (-k) = DihedralGroup.sr k := by
    simpa [r, s, mul_assoc] using h.eq
  have h2 : -k = k := DihedralGroup.sr.inj h'
  have hsum : k + k = 0 := by
    calc k + k = (-k) + k := by rw [h2]
      _ = 0 := neg_add_cancel k
  have htwo : (2 : ZMod 5) * k = 0 := by
    simpa [two_mul] using hsum
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rcases mul_eq_zero.mp htwo with h2' | hk'
  · exact two_ne_zero_zmod5 h2'
  · exact hk hk'

lemma center_eq_bot : Subgroup.center D = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have hx' := (Subgroup.mem_center_iff).mp hx
  cases x with
  | r k =>
      by_cases hk : k = 0
      · subst hk
        simp
      · exfalso
        exact rot_not_commute_s k hk (hx' s).symm
  | sr i =>
      exfalso
      have hrepr : DihedralGroup.sr i = r (-i) * s := by
        simp [r, s]
      have hcomm : Commute (r (-i) * s) (r 1) := by
        rw [← hrepr]
        exact (hx' (r 1)).symm
      exact sr_not_commute_r (-i) hcomm

lemma conj_injective : Function.Injective (MulAut.conj : D → MulAut D) := by
  intro g h hgh
  have hker : MulAut.conj (g⁻¹ * h) = 1 := by
    rw [map_mul, map_inv, hgh, inv_mul_cancel]
  have hmem : g⁻¹ * h ∈ Subgroup.center D := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : MulAut.conj (g⁻¹ * h) x = x := by
      rw [hker]
      rfl
    rw [MulAut.conj_apply] at hx
    have hx' : (g⁻¹ * h) * x = x * (g⁻¹ * h) := by
      simpa [mul_assoc] using congrArg (fun y => y * (g⁻¹ * h)) hx
    exact hx'.symm
  have hz1 : g⁻¹ * h = 1 := by
    have hmem' : g⁻¹ * h ∈ Subgroup.center D := hmem
    rw [center_eq_bot] at hmem'
    exact Subgroup.mem_bot.mp hmem'
  have hhg : h = g := by
    have := congrArg (fun y => g * y) hz1
    simpa [mul_assoc] using this
  exact hhg.symm

lemma conj_range_card :
    Nat.card (Set.range (MulAut.conj : D → MulAut D)) = 10 := by
  let e : D ≃ Set.range (MulAut.conj : D → MulAut D) :=
    Equiv.ofInjective (MulAut.conj : D → MulAut D) conj_injective
  have hD : Nat.card D = 10 := by
    simpa using DihedralGroup.nat_card (n := 5)
  rw [← Nat.card_congr e]
  exact hD

lemma closure_r_s : Subgroup.closure ({r 1, s} : Set D) = ⊤ := by
  let H : Subgroup D := Subgroup.closure ({r 1, s} : Set D)
  show H = ⊤
  rw [Subgroup.eq_top_iff']
  intro g
  have h1 : r 1 ∈ H := Subgroup.subset_closure (by simp)
  have hs : s ∈ H := Subgroup.subset_closure (by simp)
  have hr : ∀ i : ZMod 5, r i ∈ H := by
    intro i
    have hpow : r i = (r 1) ^ i.val := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [hpow]
    exact H.pow_mem h1 i.val
  cases g with
  | r i => exact hr i
  | sr i =>
      have hrepr : DihedralGroup.sr i = r (-i) * s := by
        simp [r, s]
      rw [hrepr]
      exact H.mul_mem (hr (-i)) hs

lemma aut_ext {f g : MulAut D} (hr : f (r 1) = g (r 1)) (hs : f s = g s) : f = g := by
  have h1 : (f⁻¹ * g) (r 1) = r 1 := by
    rw [MulAut.mul_apply, ← hr]
    exact MulAut.inv_apply_self (e := f) (m := r 1)
  have hs' : (f⁻¹ * g) s = s := by
    rw [MulAut.mul_apply, ← hs]
    exact MulAut.inv_apply_self (e := f) (m := s)
  have hfix : ∀ x : D, (f⁻¹ * g) x = x := by
    intro x
    have hx : x ∈ Subgroup.closure ({r 1, s} : Set D) := by
      rw [closure_r_s]
      trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact h1
      · exact hs'
    · simp
    · intro a b _ _ ha hb
      simp only [map_mul, ha, hb]
    · intro a _ ha
      simp only [map_inv, ha]
  ext x
  have hx : f⁻¹ (g x) = x := by
    simpa [MulAut.mul_apply] using hfix x
  have hfx : g x = f x := by
    have := congrArg f hx
    simpa using this
  exact hfx.symm

/-! ## Orders of elements -/

lemma order2_iff (x : D) : orderOf x = 2 ↔ ∃ a : ZMod 5, x = r a * s := by
  cases x with
  | r i =>
      constructor
      · intro h
        exfalso
        have hord := DihedralGroup.orderOf_r (n := 5) i
        rw [h] at hord
        have hg : Nat.gcd 5 i.val ∣ 5 := Nat.gcd_dvd_left 5 i.val
        have hp : Nat.Prime 5 := by norm_num
        rcases (Nat.dvd_prime hp).mp hg with h1 | h5
        · rw [h1] at hord
          norm_num at hord
        · rw [h5] at hord
          norm_num at hord
      · rintro ⟨a, ha⟩
        have hbad : DihedralGroup.r i = DihedralGroup.sr (-a) := by
          rw [ha, r_mul_s a]
        nomatch hbad
  | sr i =>
      constructor
      · intro _
        refine ⟨-i, ?_⟩
        simp [r, s]
      · intro _
        simp

lemma order5_iff_r (i : ZMod 5) : orderOf (r i) = 5 ↔ i ≠ 0 := by
  rw [DihedralGroup.orderOf_r]
  have hgcd : Nat.gcd 5 i.val = 1 ∨ Nat.gcd 5 i.val = 5 :=
    (Nat.dvd_prime (by norm_num)).mp (Nat.gcd_dvd_left 5 i.val)
  constructor
  · intro h hi
    subst hi
    simp at h
  · intro hi
    rcases hgcd with h1 | h5
    · rw [h1]
    · exfalso
      have hdvd : 5 ∣ i.val := by
        have h' := Nat.gcd_dvd_right 5 i.val
        rwa [h5] at h'
      have hlt : i.val < 5 := ZMod.val_lt i
      obtain ⟨k, hk⟩ := hdvd
      have hzero : i.val = 0 := by omega
      exact hi ((ZMod.val_eq_zero i).mp hzero)

lemma order5_iff (x : D) :
    orderOf x = 5 ↔ x = r 1 ∨ x = r 2 ∨ x = r 3 ∨ x = r 4 := by
  cases x with
  | r i =>
      rw [order5_iff_r]
      simp only [DihedralGroup.r.injEq]
      exact zmod5_ne_zero_iff i
  | sr i =>
      constructor
      · intro h
        have h2 : orderOf (DihedralGroup.sr i) = 2 := DihedralGroup.orderOf_sr i
        rw [h2] at h
        norm_num at h
      · intro h
        rcases h with h | h | h | h <;> nomatch h

lemma card_order2 : Nat.card {x : D // orderOf x = 2} = 5 := by
  let e : ZMod 5 ≃ {x : D // orderOf x = 2} :=
    { toFun := fun a => ⟨r a * s, (order2_iff (r a * s)).mpr ⟨a, rfl⟩⟩
      invFun := fun x => Classical.choose ((order2_iff x.val).mp x.property)
      left_inv := by
        intro a
        have h := Classical.choose_spec
          ((order2_iff (r a * s)).mp ((order2_iff (r a * s)).mpr ⟨a, rfl⟩))
        exact (r_mul_s_inj h).symm
      right_inv := by
        intro x
        apply Subtype.ext
        exact (Classical.choose_spec ((order2_iff x.val).mp x.property)).symm }
  rw [← Nat.card_congr e]
  exact Nat.card_zmod 5

/-! ## Conjugacy classes of rotations -/

lemma r_conj_r (a i : ZMod 5) :
    DihedralGroup.r a * DihedralGroup.r i * (DihedralGroup.r a)⁻¹ = DihedralGroup.r i := by
  simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
  congr 1
  ring

lemma sr_conj_r (a i : ZMod 5) :
    DihedralGroup.sr a * DihedralGroup.r i * (DihedralGroup.sr a)⁻¹ =
      DihedralGroup.r (-i) := by
  simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
  congr 1
  ring

lemma isConj_r_iff (i j : ZMod 5) : IsConj (r i) (r j) ↔ j = i ∨ j = -i := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    cases c with
    | r a =>
        left
        rw [r_conj_r] at hc
        exact (DihedralGroup.r.inj hc).symm
    | sr a =>
        right
        rw [sr_conj_r] at hc
        exact (DihedralGroup.r.inj hc).symm
  · rintro (hji | hji)
    · rw [hji]
      exact ⟨1, by simp [r]⟩
    · rw [hji]
      exact ⟨s, by simp [r, s]⟩

lemma not_isConj_r_sr (i j : ZMod 5) : ¬ IsConj (r i) (DihedralGroup.sr j) := by
  rw [isConj_iff]
  rintro ⟨c, hc⟩
  cases c with
  | r a =>
      rw [r_conj_r] at hc
      nomatch hc
  | sr a =>
      rw [sr_conj_r] at hc
      nomatch hc

lemma conjugatesOf_r (i : ZMod 5) :
    conjugatesOf (r i) = ({r i, r (-i)} : Set D) := by
  ext x
  simp only [conjugatesOf, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x with
  | r j =>
      constructor
      · intro hx
        rcases (isConj_r_iff i j).mp hx with h | h
        · left; rw [h]
        · right; rw [h]
      · rintro (h | h)
        · rw [h]
        · rw [h]; exact (isConj_r_iff i (-i)).mpr (Or.inr rfl)
  | sr j =>
      constructor
      · intro hx; exact (not_isConj_r_sr i j hx).elim
      · rintro (h | h) <;> nomatch h

lemma conjugatesOf_r_one : conjugatesOf (r 1) = ({r 1, r 4} : Set D) := by
  rw [conjugatesOf_r 1]
  have h : -(1 : ZMod 5) = 4 := by decide
  rw [h]

lemma conjugatesOf_r_two : conjugatesOf (r 2) = ({r 2, r 3} : Set D) := by
  rw [conjugatesOf_r 2]
  have h : -(2 : ZMod 5) = 3 := by decide
  rw [h]

lemma not_isConj_r1_r2 : ¬ IsConj (r 1) (r 2) := by
  intro h
  rcases (isConj_r_iff 1 2).mp h with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)


/-! ## Automorphisms `r i ↦ r (k * i)`, `sr i ↦ sr (k * i - a)` -/

/-- Candidate automorphism: `r i ↦ r (k * i)`, `sr i ↦ sr (k * i - a)`. -/
def autFun (k a : ZMod 5) (x : D) : D :=
  match x with
  | DihedralGroup.r i => DihedralGroup.r (k * i)
  | DihedralGroup.sr i => DihedralGroup.sr (k * i - a)

def autHom (k a : ZMod 5) : D →* D where
  toFun := autFun k a
  map_one' := by
    rw [DihedralGroup.one_def]
    simp [autFun]
  map_mul' := by
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [DihedralGroup.r_mul_r, autFun]
      congr 1
      ring
    · simp only [DihedralGroup.r_mul_sr, autFun]
      congr 1
      ring
    · simp only [DihedralGroup.sr_mul_r, autFun]
      congr 1
      ring
    · simp only [DihedralGroup.sr_mul_sr, autFun]
      congr 1
      ring

lemma autFun_injective (k a : ZMod 5) (hk : k ≠ 0) :
    Function.Injective (autFun k a) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro x y h
  rcases x with i | i <;> rcases y with j | j
  · simp only [autFun, DihedralGroup.r.injEq] at h
    rw [DihedralGroup.r.injEq]
    exact mul_left_cancel₀ hk h
  · simp only [autFun] at h
    nomatch h
  · simp only [autFun] at h
    nomatch h
  · simp only [autFun, DihedralGroup.sr.injEq] at h
    rw [DihedralGroup.sr.injEq]
    have h2 : k * i = k * j := by
      have := congrArg (fun z : ZMod 5 => z + a) h
      simpa using this
    exact mul_left_cancel₀ hk h2

lemma autFun_surjective (k a : ZMod 5) (hk : k ≠ 0) :
    Function.Surjective (autFun k a) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro y
  rcases y with m | m
  · refine ⟨DihedralGroup.r (k⁻¹ * m), ?_⟩
    simp only [autFun]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  · refine ⟨DihedralGroup.sr (k⁻¹ * (m + a)), ?_⟩
    simp only [autFun]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
    ring

noncomputable def autEquiv (k a : ZMod 5) (hk : k ≠ 0) : MulAut D :=
  MulEquiv.ofBijective (autHom k a) ⟨autFun_injective k a hk, autFun_surjective k a hk⟩

lemma autEquiv_r (k a : ZMod 5) (hk : k ≠ 0) (i : ZMod 5) :
    autEquiv k a hk (r i) = r (k * i) := rfl

lemma autEquiv_sr (k a : ZMod 5) (hk : k ≠ 0) (i : ZMod 5) :
    autEquiv k a hk (DihedralGroup.sr i) = DihedralGroup.sr (k * i - a) := rfl

lemma autEquiv_s (k a : ZMod 5) (hk : k ≠ 0) :
    autEquiv k a hk s = DihedralGroup.sr (-a) := by
  change autEquiv k a hk (DihedralGroup.sr 0) = DihedralGroup.sr (-a)
  rw [autEquiv_sr]
  simp

lemma exists_aut_pair (k j : ZMod 5) (hk : k ≠ 0) :
    ∃ f : MulAut D, f (r 1) = r k ∧ f s = DihedralGroup.sr j := by
  refine ⟨autEquiv k (-j) hk, ?_, ?_⟩
  · rw [autEquiv_r]
    simp
  · rw [autEquiv_s]
    simp

lemma order5_rep (x : D) (hx : orderOf x = 5) :
    ∃ k : ZMod 5, k ≠ 0 ∧ x = r k := by
  rcases (order5_iff x).mp hx with h | h | h | h
  · exact ⟨1, one_ne_zero_zmod5, h⟩
  · exact ⟨2, two_ne_zero_zmod5, h⟩
  · exact ⟨3, three_ne_zero_zmod5, h⟩
  · exact ⟨4, four_ne_zero_zmod5, h⟩

noncomputable def autToProd :
    MulAut D → {x : D // orderOf x = 5} × {x : D // orderOf x = 2} :=
  fun f =>
    (⟨f (r 1), by
        rw [MulEquiv.orderOf_eq]
        exact DihedralGroup.orderOf_r_one⟩,
     ⟨f s, by
        rw [MulEquiv.orderOf_eq]
        simp [s]⟩)

lemma autToProd_injective : Function.Injective autToProd := by
  intro f g h
  apply aut_ext
  · have h1 := congrArg (fun p => (p.1.1 : D)) h
    simpa [autToProd] using h1
  · have h2 := congrArg (fun p => (p.2.1 : D)) h
    simpa [autToProd] using h2

lemma autToProd_surjective : Function.Surjective autToProd := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨k, hk, rfl⟩ := order5_rep x hx
  obtain ⟨a, ha⟩ := (order2_iff y).mp hy
  refine ⟨autEquiv k a hk, ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    show autEquiv k a hk (r 1) = r k
    rw [autEquiv_r]
    simp
  · apply Subtype.ext
    show autEquiv k a hk s = y
    rw [ha, autEquiv_s]
    exact (r_mul_s a).symm

noncomputable def autProdEquiv :
    MulAut D ≃ {x : D // orderOf x = 5} × {x : D // orderOf x = 2} :=
  Equiv.ofBijective autToProd ⟨autToProd_injective, autToProd_surjective⟩

lemma card_order5 : Nat.card {x : D // orderOf x = 5} = 4 := by
  let e : {x : D // orderOf x = 5} ≃ {i : ZMod 5 // i ≠ 0} :=
    { toFun := fun x =>
        ⟨Classical.choose (order5_rep x.1 x.2),
         (Classical.choose_spec (order5_rep x.1 x.2)).1⟩
      invFun := fun i => ⟨r i.1, (order5_iff_r i.1).mpr i.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact (Classical.choose_spec (order5_rep x.1 x.2)).2.symm
      right_inv := by
        intro i
        apply Subtype.ext
        have hspec := (Classical.choose_spec
          (order5_rep (r i.1) ((order5_iff_r i.1).mpr i.2))).2
        exact (DihedralGroup.r.inj hspec).symm }
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (p := fun x : ZMod 5 => x = 0)]
  rw [ZMod.card 5, Fintype.card_subtype_eq (0 : ZMod 5)]

lemma card_mulAut : Nat.card (MulAut D) = 20 := by
  rw [Nat.card_congr autProdEquiv, Nat.card_prod, card_order5, card_order2]

lemma exists_aut_of_order5 (x : D) (hx : orderOf x = 5) :
    ∃ f : MulAut D, f (r 1) = x := by
  rcases (order5_iff x).mp hx with h | h | h | h
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨autEquiv 2 0 two_ne_zero_zmod5, by rw [h, autEquiv_r]; simp⟩
  · exact ⟨autEquiv 3 0 three_ne_zero_zmod5, by rw [h, autEquiv_r]; simp⟩
  · exact ⟨autEquiv 4 0 four_ne_zero_zmod5, by rw [h, autEquiv_r]; simp⟩

lemma aut_exists_pair (f : MulAut D) :
    ∃ k j : ZMod 5, k ≠ 0 ∧ f (r 1) = r k ∧ f s = DihedralGroup.sr j := by
  have h1 : orderOf (f (r 1)) = 5 := by
    rw [MulEquiv.orderOf_eq]
    exact DihedralGroup.orderOf_r_one
  have h2 : orderOf (f s) = 2 := by
    rw [MulEquiv.orderOf_eq]
    simp [s]
  obtain ⟨k, hk, hfk⟩ := order5_rep (f (r 1)) h1
  obtain ⟨a, ha⟩ := (order2_iff (f s)).mp h2
  refine ⟨k, -a, hk, hfk, ?_⟩
  rw [ha]
  exact r_mul_s a

lemma step4_witness :
    ∃ φ : MulAut D,
      (∀ a : ZMod 5, φ (r a) = r (2 * a)) ∧
      (∀ a : ZMod 5, φ (r a * s) = r (2 * a) * s) ∧
      φ (r 1) = r 2 ∧
      ¬ IsConj (φ (r 1)) (r 1) ∧
      ¬ ∃ g : D, MulAut.conj g = φ := by
  refine ⟨autEquiv 2 0 two_ne_zero_zmod5, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [autEquiv_r]
  · intro a
    rw [r_mul_s a, r_mul_s (2 * a)]
    rw [autEquiv_sr]
    congr 1
    ring
  · rw [autEquiv_r]
    simp
  · intro h
    have hphi : autEquiv 2 0 two_ne_zero_zmod5 (r 1) = r 2 := by
      rw [autEquiv_r]
      simp
    have h2 : IsConj (r 2) (r 1) := by
      rwa [hphi] at h
    exact not_isConj_r1_r2 (IsConj.symm h2)
  · rintro ⟨g, hg⟩
    have h1 : MulAut.conj g (r 1) = autEquiv 2 0 two_ne_zero_zmod5 (r 1) := by
      rw [hg]
    rw [MulAut.conj_apply] at h1
    have hphi : autEquiv 2 0 two_ne_zero_zmod5 (r 1) = r 2 := by
      rw [autEquiv_r]
      simp
    rw [hphi] at h1
    exact not_isConj_r1_r2 (isConj_iff.mpr ⟨g, h1⟩)

end Exercise42

open Exercise42

theorem main :
    -- Step 1: the center is trivial, conjugation is injective, and |Inn(D_5)| = 10.
    Subgroup.center D = ⊥ ∧
    Function.Injective (MulAut.conj : D → MulAut D) ∧
    Nat.card (Set.range (MulAut.conj : D → MulAut D)) = 10 ∧
    -- The two non-commutation computations supporting Step 1.
    (∀ a : ZMod 5, ¬ Commute (r a * s) (r 1)) ∧
    (∀ k : ZMod 5, k ≠ 0 → ¬ Commute (r k) s) ∧
    -- Step 2: r and s generate D_5, so an automorphism is determined by f(r) and f(s).
    Subgroup.closure ({r 1, s} : Set D) = ⊤ ∧
    (∀ f g : MulAut D, f (r 1) = g (r 1) → f s = g s → f = g) ∧
    -- Step 3: the reflections are exactly the elements of order 2 (five choices).
    (∀ x : D, orderOf x = 2 ↔ ∃ a : ZMod 5, x = r a * s) ∧
    (∀ f : MulAut D, ∃ a : ZMod 5, f s = r a * s) ∧
    Nat.card {x : D // orderOf x = 2} = 5 ∧
    -- Step 4 corrected: order 5 elements are r, r^2, r^3, r^4; they form two classes.
    (∀ x : D, orderOf x = 5 ↔ x = r 1 ∨ x = r 2 ∨ x = r 3 ∨ x = r 4) ∧
    (∀ f : MulAut D, orderOf (f (r 1)) = 5) ∧
    conjugatesOf (r 1) = ({r 1, r 4} : Set D) ∧
    conjugatesOf (r 2) = ({r 2, r 3} : Set D) ∧
    ¬ IsConj (r 1) (r 2) ∧
    -- Every element of order 5 occurs as f(r) for some automorphism f.
    (∀ x : D, orderOf x = 5 → ∃ f : MulAut D, f (r 1) = x) ∧
    -- The witness automorphism f(r^a s^eps) = r^(2a) s^eps, which refutes Step 4.
    (∃ φ : MulAut D,
      (∀ a : ZMod 5, φ (r a) = r (2 * a)) ∧
      (∀ a : ZMod 5, φ (r a * s) = r (2 * a) * s) ∧
      φ (r 1) = r 2 ∧
      ¬ IsConj (φ (r 1)) (r 1) ∧
      ¬ ∃ g : D, MulAut.conj g = φ) ∧
    -- Consequences: the Step 4 assertion is false, and not every automorphism is inner.
    (¬ ∀ f : MulAut D, IsConj (f (r 1)) (r 1)) ∧
    (¬ ∀ f : MulAut D, ∃ g : D, MulAut.conj g = f) ∧
    -- The correct count: 20 automorphisms; all 20 candidates occur and exist.
    Nat.card (MulAut D) = 20 ∧
    (∀ k j : ZMod 5, k ≠ 0 → ∃ f : MulAut D, f (r 1) = r k ∧ f s = DihedralGroup.sr j) ∧
    (∀ f : MulAut D, ∃ k j : ZMod 5, k ≠ 0 ∧
      f (r 1) = r k ∧ f s = DihedralGroup.sr j) := by
  refine ⟨center_eq_bot, conj_injective, conj_range_card,
    sr_not_commute_r, rot_not_commute_s,
    closure_r_s, (fun f g h1 h2 => aut_ext h1 h2),
    order2_iff, ?_, card_order2,
    order5_iff, ?_, conjugatesOf_r_one, conjugatesOf_r_two, not_isConj_r1_r2,
    exists_aut_of_order5, step4_witness,
    ?_, ?_, card_mulAut, exists_aut_pair, aut_exists_pair⟩
  · intro f
    have h2 : orderOf (f s) = 2 := by
      rw [MulEquiv.orderOf_eq]
      simp [s]
    exact (order2_iff (f s)).mp h2
  · intro f
    rw [MulEquiv.orderOf_eq]
    exact DihedralGroup.orderOf_r_one
  · intro hall
    obtain ⟨φ, -, -, -, hnot, -⟩ := step4_witness
    exact hnot (hall φ)
  · intro hall
    obtain ⟨φ, -, -, -, -, hno⟩ := step4_witness
    exact hno (hall φ)

end Arche.Lessons.EasyPieces.AutomorphismsOfD5
