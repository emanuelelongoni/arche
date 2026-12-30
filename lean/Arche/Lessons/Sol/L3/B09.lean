import Arche.Lessons.Catalogue.Actions.Necklaces
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-! Certificates for worked solutions: counting colourings of necklaces, and the fixed point
congruence for groups of prime power order. -/

namespace Arche.Lessons.Sol.L3.B09

open MulAction Finset
open Arche.Lessons.Catalogue.Actions.Necklaces

/-! ### Shared lemmas on colourings of beads -/

variable {n d k : ℕ}

lemma gen_smul_apply (m : ℕ) (f : Colouring n k) (i : ZMod n) :
    ((gen n) ^ m • f) i = f (i - m) := by
  rw [smul_colouring]
  congr 1
  rw [inv_smul_eq_iff, gen_pow, sub_add_cancel]

/-- The colouring of `n` beads that repeats a colouring of `d` beads. -/
def pull (hd : d ∣ n) (h : Colouring d k) : Colouring n k := fun i => h (ZMod.castHom hd (ZMod d) i)

lemma pull_inj (hd : d ∣ n) : Function.Injective (pull (k := k) hd) := fun a b e => by
  funext x
  obtain ⟨i, rfl⟩ := ZMod.castHom_surjective hd x
  exact congrFun e i

lemma smul_pull (hd : d ∣ n) (m : ℕ) (h : Colouring d k) :
    (gen n) ^ m • pull hd h = pull hd ((gen d) ^ m • h) := by
  funext i
  rw [gen_smul_apply]
  simp only [pull, gen_smul_apply, map_sub, map_natCast]

lemma fixed_iff_pull [NeZero n] [NeZero d] (hd : d ∣ n) (f : Colouring n k) :
    (gen n) ^ d • f = f ↔ ∃ h : Colouring d k, pull hd h = f := by
  constructor
  · intro hf
    have shift (i : ZMod n) : f (i + d) = f i := by
      have := congrFun hf (i + d)
      rw [gen_smul_apply, add_sub_cancel_right] at this
      exact this.symm
    have many (x : ZMod n) (t : ℕ) : f (x + (d * t : ℕ)) = f x := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← ih, ← shift (x + (d * t : ℕ))]
        congr 1
        push_cast
        ring
    refine ⟨fun x => f ((x.val : ℕ) : ZMod n), ?_⟩
    funext i
    have hv : (ZMod.castHom hd (ZMod d) i).val = i.val % d := by
      conv_lhs => rw [← ZMod.natCast_zmod_val i, map_natCast]
      rw [ZMod.val_natCast]
    change f (((ZMod.castHom hd (ZMod d) i).val : ℕ) : ZMod n) = f i
    rw [hv, ← many _ (i.val / d), ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · rintro ⟨h, rfl⟩
    rw [smul_pull, (gen_pow_eq_one d).mpr dvd_rfl, one_smul]

/-- A rotation `g` fixes what `r^(n / order g)` fixes. -/
lemma fixed_iff_gen [NeZero n] (g : Rot n) (f : Colouring n k) :
    g • f = f ↔ (gen n) ^ (n / orderOf g) • f = f := by
  obtain ⟨j, rfl⟩ := exists_pow g
  have hg : n / orderOf ((gen n) ^ j) = n.gcd j := by
    rw [orderOf_pow, order_gen, Nat.div_div_self (Nat.gcd_dvd_left _ _) (NeZero.ne n)]
  rw [hg]
  change (gen n) ^ j ∈ stabilizer (Rot n) f ↔ (gen n) ^ n.gcd j ∈ stabilizer (Rot n) f
  constructor
  · intro h
    have e : (gen n) ^ (n.gcd j) = ((gen n) ^ j) ^ (Nat.gcdB n j) := by
      have hn : (gen n) ^ (n : ℤ) = 1 := by
        rw [zpow_natCast]; exact (gen_pow_eq_one n).mpr dvd_rfl
      rw [← zpow_natCast (gen n) (n.gcd j), Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, hn, one_zpow,
        one_mul, zpow_mul, zpow_natCast]
    rw [e]
    exact Subgroup.zpow_mem _ h _
  · intro h
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n j
    have e : (gen n) ^ j = ((gen n) ^ n.gcd j) ^ c := by rw [← pow_mul, ← hc]
    rw [e]
    exact Subgroup.pow_mem _ h _

/-- A sum over the rotations of a function of the order, grouped by the order. -/
lemma sum_rot [NeZero n] [Fintype (Rot n)] (F : ℕ → ℚ) :
    ∑ g : Rot n, F (orderOf g) = ∑ e ∈ n.divisors, (Nat.totient e : ℚ) * F e := by
  classical
  have cardG : Fintype.card (Rot n) = n := by rw [← Nat.card_eq_fintype_card, card_rot]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := n.divisors)
    (g := fun g : Rot n => orderOf g) fun g _ => Nat.mem_divisors.mpr
      ⟨by simpa only [cardG] using orderOf_dvd_card (x := g), NeZero.ne n⟩]
  refine Finset.sum_congr rfl fun e he => ?_
  have each : ∀ g ∈ univ.filter (fun g : Rot n => orderOf g = e), F (orderOf g) = F e := by
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul,
    IsCyclic.card_orderOf_eq_totient (by rw [cardG]; exact Nat.dvd_of_mem_divisors he)]

lemma burnside [NeZero n] (X : Type) [Finite X] [MulAction (Rot n) X] (F : ℕ → ℚ)
    (h : ∀ g : Rot n, (Nat.card (fixedBy X g) : ℚ) = F (orderOf g)) :
    (Nat.card (orbitRel.Quotient (Rot n) X) : ℚ)
      = 1 / n * ∑ e ∈ n.divisors, (Nat.totient e : ℚ) * F e := by
  classical
  have := Fintype.ofFinite (Rot n)
  have := Fintype.ofFinite X
  have average := Arche.OrbitCounting.countFirst (Rot n) X
  rw [card_rot] at average
  refine average.trans ?_
  congr 1
  rw [← sum_rot F]
  exact Finset.sum_congr rfl fun g _ => h g

/-! ### Exercise 12: necklaces with `m` black beads -/

/-- The number of black beads; the colour `1` is black. -/
def blacks [NeZero n] (f : Colouring n 2) : ℕ := (univ.filter fun i => f i = 1).card

lemma blacks_smul [NeZero n] (g : Rot n) (f : Colouring n 2) : blacks (g • f) = blacks f := by
  refine Finset.card_equiv (MulAction.toPerm g⁻¹) fun i => ?_
  simp only [mem_filter, mem_univ, true_and, smul_colouring, toPerm_apply]

/-- The colourings with exactly `m` black beads. -/
def Y (n m : ℕ) [NeZero n] : SubMulAction (Rot n) (Colouring n 2) where
  carrier := {f | blacks f = m}
  smul_mem' g f hf := (blacks_smul g f).trans hf

lemma blacks_pull [NeZero n] [NeZero d] (hd : d ∣ n) (h : Colouring d 2) :
    blacks (pull hd h) = n / d * blacks h := by
  classical
  let c := ZMod.castHom hd (ZMod d)
  let F (x : ZMod d) := univ.filter fun i : ZMod n => c i = x
  have same (x : ZMod d) : (F x).card = (F 0).card := by
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective hd x
    refine Finset.card_equiv (Equiv.subRight a) fun i => ?_
    simp only [F, mem_filter, mem_univ, true_and, Equiv.subRight_apply, c, map_sub, ha, sub_eq_zero]
  have count (s : Finset (ZMod d)) : (univ.filter fun i : ZMod n => c i ∈ s).card
      = s.card * (F 0).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := s) fun i hi => by simpa using hi]
    rw [Finset.sum_congr rfl (g := fun _ => (F 0).card), Finset.sum_const, smul_eq_mul]
    intro x hx
    rw [← same x]
    congr 1
    ext i
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
  have total := count univ
  simp only [mem_univ, filter_true, card_univ, ZMod.card] at total
  have size : (F 0).card = n / d := by
    conv_rhs => rw [total]
    rw [Nat.mul_div_cancel_left _ (NeZero.pos d)]
  have := count (univ.filter fun x => h x = 1)
  rw [size, mul_comm] at this
  unfold blacks
  rw [← this]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rfl

lemma card_blacks [NeZero d] (c : ℕ) :
    Nat.card {h : Colouring d 2 // blacks h = c} = d.choose c := by
  classical
  let e : {h : Colouring d 2 // blacks h = c} ≃ (univ : Finset (ZMod d)).powersetCard c :=
    { toFun := fun h => ⟨univ.filter fun i => h.1 i = 1,
        mem_powersetCard.mpr ⟨subset_univ _, h.2⟩⟩
      invFun := fun s => ⟨fun i => if i ∈ s.1 then 1 else 0, by
        have := (mem_powersetCard.mp s.2).2
        unfold blacks
        refine Eq.trans ?_ this
        congr 1
        ext i
        by_cases hi : i ∈ s.1 <;> simp [hi]⟩
      left_inv := fun h => by
        apply Subtype.ext
        funext i
        have : ∀ x : Fin 2, (if x = 1 then (1 : Fin 2) else 0) = x := by decide
        simpa using this (h.1 i)
      right_inv := fun s => by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ s.1 <;> simp [hi] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard,
    card_univ, ZMod.card]

lemma fixed_Y (n m : ℕ) [NeZero n] (g : Rot n) :
    Nat.card (fixedBy (Y n m) g)
      = if orderOf g ∣ m then (n / orderOf g).choose (m / orderOf g) else 0 := by
  have he : orderOf g ∣ n := by
    have := orderOf_dvd_natCard g
    rwa [card_rot] at this
  set e := orderOf g with hedef
  set d := n / e with hddef
  have hd : d ∣ n := Nat.div_dvd_of_dvd he
  have : NeZero d := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) he)
    (Nat.pos_of_dvd_of_pos he (NeZero.pos n))).ne'⟩
  have hnd : n / d = e := Nat.div_div_self he (NeZero.ne n)
  have E : Nat.card {h : Colouring d 2 // e * blacks h = m} = Nat.card (fixedBy (Y n m) g) := by
    let φ : {h : Colouring d 2 // e * blacks h = m} → fixedBy (Y n m) g := fun h =>
      ⟨⟨pull hd h.1, show blacks (pull hd h.1) = m by rw [blacks_pull, hnd]; exact h.2⟩,
        Subtype.ext ((fixed_iff_gen g _).mpr ((fixed_iff_pull hd _).mpr ⟨h.1, rfl⟩))⟩
    refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
    · intro a b hab
      exact Subtype.ext (pull_inj hd (congrArg (fun y => (y.1 : Y n m).1) hab))
    · rintro ⟨⟨f, hf⟩, hfix⟩
      have : g • f = f := congrArg Subtype.val hfix
      obtain ⟨h, rfl⟩ := (fixed_iff_pull hd _).mp ((fixed_iff_gen g _).mp this)
      have hb : blacks (pull hd h) = m := hf
      rw [blacks_pull, hnd] at hb
      exact ⟨⟨h, hb⟩, rfl⟩
  rw [← E]
  have epos : 0 < e := Nat.pos_of_dvd_of_pos he (NeZero.pos n)
  split_ifs with hm
  · rw [← card_blacks (d := d) (m / e)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    constructor
    · intro h1
      rw [← h1, Nat.mul_div_cancel_left _ epos]
    · intro h1
      rw [h1, Nat.mul_div_cancel' hm]
  · have : IsEmpty {h : Colouring d 2 // e * blacks h = m} :=
      ⟨fun h => hm ⟨_, h.2.symm⟩⟩
    exact Nat.card_of_isEmpty

/-- x.grp.actions.colourings.12.solution: the number of necklaces of `n` beads, `m` of them black,
and its value `4` for `n = 6`, `m = 3`. -/
theorem colourings12 :
    (∀ (n m : ℕ) [NeZero n], m ≤ n →
      (Nat.card (orbitRel.Quotient (Rot n) (Y n m)) : ℚ)
        = 1 / n * ∑ d ∈ (n.gcd m).divisors,
            (Nat.totient d : ℚ) * ((n / d).choose (m / d) : ℚ)) ∧
    Nat.card (orbitRel.Quotient (Rot 6) (Y 6 3)) = 4 := by
  have main : ∀ (n m : ℕ) [NeZero n],
      (Nat.card (orbitRel.Quotient (Rot n) (Y n m)) : ℚ)
        = 1 / n * ∑ d ∈ (n.gcd m).divisors,
            (Nat.totient d : ℚ) * ((n / d).choose (m / d) : ℚ) := by
    intro n m _
    have : Finite (Y n m) := Subtype.finite
    rw [burnside (Y n m) (fun e => if e ∣ m then ((n / e).choose (m / e) : ℚ) else 0)
      (fun g => by rw [fixed_Y]; split_ifs <;> simp)]
    congr 1
    have filt : (n.gcd m).divisors = n.divisors.filter (· ∣ m) := by
      ext e
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      have : n.gcd m ≠ 0 := fun h => NeZero.ne n (Nat.gcd_eq_zero_iff.mp h).1
      exact ⟨fun h => ⟨⟨h.1.1, NeZero.ne n⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, this⟩⟩
    rw [filt, sum_filter]
    exact sum_congr rfl fun e _ => by split_ifs <;> simp
  refine ⟨fun n m _ _ => main n m, ?_⟩
  have h := main 6 3
  rw [show (Nat.gcd 6 3).divisors = {1, 3} by decide, sum_pair (by decide),
    Nat.totient_one, show Nat.totient 3 = 2 by decide,
    show Nat.choose (6 / 1) (3 / 1) = 20 by decide,
    show Nat.choose (6 / 3) (3 / 3) = 2 by decide] at h
  norm_num at h
  exact_mod_cast h

/-! ### Exercise 13: primitive necklaces -/

/-- A colouring is primitive if only the identity rotation fixes it. -/
def Primitive (f : Colouring n k) : Prop := ∀ g : Rot n, g • f = f → g = 1

/-- The number of necklaces made of primitive colourings. -/
noncomputable def L (k m : ℕ) : ℕ :=
  {q : orbitRel.Quotient (Rot m) (Colouring m k) | ∃ f, Primitive f ∧ Quotient.mk'' f = q}.ncard

lemma primitive_iff [NeZero n] (f : Colouring n k) : Primitive f ↔ period f = n := by
  have h1 : Primitive f ↔ stabilizer (Rot n) f = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; rfl
  have mul := Subgroup.card_mul_index (stabilizer (Rot n) f)
  rw [card_rot] at mul
  rw [h1]
  unfold Arche.Lessons.Catalogue.Actions.Necklaces.period
  constructor
  · intro h
    rw [h, Subgroup.index_bot, card_rot]
  · intro h
    rw [h] at mul
    exact Subgroup.eq_bot_of_card_eq _
      (Nat.eq_of_mul_eq_mul_right (NeZero.pos n) (by rw [one_mul]; exact mul))

lemma count_orbits {G X : Type*} [Group G] [MulAction G X] [Finite X] (S : Set X) (p : ℕ)
    (inv : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) (size : ∀ x ∈ S, Nat.card (orbit G x) = p) :
    {q : orbitRel.Quotient G X | ∃ x, x ∈ S ∧ Quotient.mk'' x = q}.ncard * p = S.ncard := by
  classical
  have := Fintype.ofFinite X
  set T := {q : orbitRel.Quotient G X | ∃ x, x ∈ S ∧ Quotient.mk'' x = q} with hT
  have : Finite (orbitRel.Quotient G X) := Quotient.finite _
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' T]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (Quotient.mk'' x : orbitRel.Quotient G X))
    (s := S.toFinset) (t := T.toFinset)
    fun x hx => by
      rw [mem_coe, Set.mem_toFinset]
      exact ⟨x, by simpa using hx, rfl⟩]
  rw [Finset.sum_congr rfl (g := fun _ => p), Finset.sum_const, smul_eq_mul]
  intro q hq
  obtain ⟨x, hx, rfl⟩ := Set.mem_toFinset.mp hq
  rw [← size x hx, Nat.card_eq_card_toFinset]
  congr 1
  ext y
  simp only [mem_filter, Set.mem_toFinset, Quotient.eq'', orbitRel_apply]
  constructor
  · exact fun h => h.2
  · rintro ⟨g, rfl⟩
    exact ⟨inv g x hx, mem_orbit x g⟩

lemma L_mul (k p : ℕ) [NeZero p] : L k p * p = A p k p := by
  classical
  have h := count_orbits (G := Rot p) (X := Colouring p k) {f | Primitive f} p
    (fun g f (hf : Primitive f) a (ha : a • g • f = g • f) => by
      refine hf a (MulAction.injective g ?_)
      change g • a • f = g • f
      rw [smul_smul, show g * a = a * g from
        (IsCyclic.commGroup (α := Rot p)).mul_comm g a, mul_smul]
      exact ha)
    (fun f (hf : Primitive f) => by rw [orbit_size, (primitive_iff f).mp hf])
  unfold L
  refine h.trans ?_
  rw [A, Set.ncard_eq_toFinset_card']
  congr 1
  ext f
  simp [primitive_iff]

lemma A_eq [NeZero n] {p : ℕ} [NeZero p] (hp : p ∣ n) : A n k p = A p k p := by
  classical
  have per (h : Colouring p k) : period (pull hp h) = period h := by
    have key (m : ℕ) : period (pull hp h) ∣ m ↔ period h ∣ m := by
      rw [← fixed_iff_period, ← fixed_iff_period, smul_pull]
      exact (pull_inj hp).eq_iff
    exact Nat.dvd_antisymm ((key _).mpr dvd_rfl) ((key _).mp dvd_rfl)
  unfold A
  symm
  refine Finset.card_bij (fun h _ => pull hp h) (fun h hh => ?_)
    (fun a _ b _ e => pull_inj hp e) fun f hf => ?_
  · simpa [per] using hh
  · have hf' : period f = p := by simpa using hf
    obtain ⟨h, rfl⟩ := (fixed_iff_pull hp f).mp ((fixed_iff_period f p).mpr (by rw [hf']))
    exact ⟨h, by simpa [per] using hf', rfl⟩

lemma identities (n k : ℕ) [NeZero n] :
    k ^ n = ∑ d ∈ n.divisors, d * L k d ∧ N n k = ∑ d ∈ n.divisors, L k d := by
  have each : ∀ p ∈ n.divisors, A n k p = p * L k p := by
    intro p hp
    have hp' := Nat.dvd_of_mem_divisors hp
    have : NeZero p := ⟨(Nat.pos_of_dvd_of_pos hp' (NeZero.pos n)).ne'⟩
    rw [A_eq hp', ← L_mul, mul_comm]
  constructor
  · rw [star (n := n) (k := k) dvd_rfl]
    exact sum_congr rfl each
  · have h := orbits_by_period (n := n) (k := k)
    have : (N n k : ℚ) = ∑ d ∈ n.divisors, (L k d : ℚ) := by
      rw [h]
      refine sum_congr rfl fun p hp => ?_
      have hp' := Nat.dvd_of_mem_divisors hp
      have : (p : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hp' (NeZero.pos n)).ne'
      rw [each p hp, Nat.cast_mul]
      field_simp
    exact_mod_cast this

/-- x.grp.actions.colourings.13.solution: `n` divides the necklace sum (with Fermat's congruence for
a prime), the two identities for primitive necklaces, and the values for two colours. -/
theorem colourings13 :
    (∀ n k : ℕ, 0 < n → 0 < k → n ∣ ∑ d ∈ n.divisors, Nat.totient d * k ^ (n / d)) ∧
    (∀ p k : ℕ, p.Prime → 0 < k → (p : ℤ) ∣ (k : ℤ) ^ p - k) ∧
    (∀ n k : ℕ, 0 < n → k ^ n = ∑ d ∈ n.divisors, d * L k d ∧
      N n k = ∑ d ∈ n.divisors, L k d) ∧
    L 2 1 = 2 ∧ L 2 2 = 1 ∧ L 2 3 = 2 ∧ L 2 6 = 9 ∧
    1 * L 2 1 + 2 * L 2 2 + 3 * L 2 3 + 6 * L 2 6 = 2 ^ 6 ∧
    L 2 1 + L 2 2 + L 2 3 + L 2 6 = 14 ∧ N 6 2 = 14 := by
  have dvd : ∀ n k : ℕ, 0 < n → n ∣ ∑ d ∈ n.divisors, Nat.totient d * k ^ (n / d) := by
    intro n k hn
    have : NeZero n := ⟨hn.ne'⟩
    have f := (by_cycles n k).1
    have ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨N n k, ?_⟩
    have : ((∑ d ∈ n.divisors, Nat.totient d * k ^ (n / d) : ℕ) : ℚ) = ((n * N n k : ℕ) : ℚ) := by
      push_cast
      rw [f]
      field_simp
    exact_mod_cast this
  have ids : ∀ n k : ℕ, 0 < n → k ^ n = ∑ d ∈ n.divisors, d * L k d ∧
      N n k = ∑ d ∈ n.divisors, L k d := by
    intro n k hn
    have : NeZero n := ⟨hn.ne'⟩
    exact identities n k
  have h1 := (ids 1 2 (by norm_num)).1
  have h2 := (ids 2 2 (by norm_num)).1
  have h3 := (ids 3 2 (by norm_num)).1
  have h6 := (ids 6 2 (by norm_num)).1
  have h6' := (ids 6 2 (by norm_num)).2
  rw [show Nat.divisors 1 = {1} by decide, sum_singleton] at h1
  rw [show Nat.divisors 2 = {1, 2} by decide, sum_pair (by decide)] at h2
  rw [show Nat.divisors 3 = {1, 3} by decide, sum_pair (by decide)] at h3
  have six : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [six, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at h6 h6'
  refine ⟨fun n k hn _ => dvd n k hn, ?_, ids, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩
  intro p k hp _
  have h := dvd p k hp.pos
  rw [hp.sum_divisors, Nat.totient_prime hp, Nat.div_self hp.pos, Nat.totient_one, Nat.div_one,
    pow_one, one_mul] at h
  have h' : (p : ℤ) ∣ ((p : ℤ) - 1) * k + (k : ℤ) ^ p := by
    have := Int.natCast_dvd_natCast.mpr h
    push_cast [Nat.cast_sub hp.one_le] at this
    exact this
  have := dvd_sub h' (dvd_mul_right (p : ℤ) k)
  convert this using 1
  ring

/-! ### Exercise 16: proper colourings -/

/-- The number of cyclic sequences of length `d` in which neighbours differ. -/
noncomputable def P (k d : ℕ) : ℕ := Nat.card {x : ZMod d → Fin k // ∀ t, x t ≠ x (t + 1)}

/-- Sequences of length `m + 1` in which each term differs from the next. -/
def Path (k m : ℕ) := {x : Fin (m + 1) → Fin k // ∀ i : Fin m, x i.castSucc ≠ x i.succ}

instance (k m : ℕ) : Finite (Path k m) := Subtype.finite

lemma card_path (k m : ℕ) : Nat.card (Path k m) = k * (k - 1) ^ m := by
  induction m with
  | zero =>
    have : Nat.card (Path k 0) = Nat.card (Fin 1 → Fin k) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x i => i.elim0)
    rw [this]
    simp
  | succ m ih =>
    have e : Path k (m + 1) ≃ Σ x : Path k m, {c : Fin k // x.1 (Fin.last m) ≠ c} :=
      { toFun := fun y => ⟨⟨Fin.init y.1, fun i => by
            have := y.2 i.castSucc
            rw [Fin.succ_castSucc] at this
            exact this⟩,
          ⟨y.1 (Fin.last (m + 1)), by
            have := y.2 (Fin.last m)
            rw [Fin.succ_last] at this
            exact this⟩⟩
        invFun := fun z => ⟨Fin.snoc z.1.1 z.2.1, fun i => by
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
            exact z.2.2
          | cast i =>
            rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact z.1.2 i⟩
        left_inv := fun y => Subtype.ext (Fin.snoc_init_self y.1)
        right_inv := fun z => by
          obtain ⟨⟨x, hx⟩, ⟨c, hc⟩⟩ := z
          refine Sigma.subtype_ext (Subtype.ext ?_) ?_
          · change Fin.init (Fin.snoc x c : Fin (m + 2) → Fin k) = x
            exact Fin.init_snoc (α := fun _ => Fin k) _ _
          · change (Fin.snoc x c : Fin (m + 2) → Fin k) (Fin.last (m + 1)) = c
            exact Fin.snoc_last (α := fun _ => Fin k) _ _ }
    have := Fintype.ofFinite (Path k m)
    have c (x : Path k m) : Nat.card {c : Fin k // x.1 (Fin.last m) ≠ c} = k - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq']
    rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun x _ => c x, sum_const, card_univ,
      ← Nat.card_eq_fintype_card, ih, smul_eq_mul, pow_succ, mul_assoc]

/-- The cyclic sequences of length `m + 1`. -/
def Cyc (k m : ℕ) := {x : Fin (m + 1) → Fin k // ∀ t, x t ≠ x (t + 1)}

instance (k m : ℕ) : Finite (Cyc k m) := Subtype.finite

lemma cyc_iff {m : ℕ} (x : Fin (m + 1) → Fin k) :
    (∀ t, x t ≠ x (t + 1)) ↔ (∀ i : Fin m, x i.castSucc ≠ x i.succ) ∧ x (Fin.last m) ≠ x 0 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · simpa [Fin.coeSucc_eq_succ] using h i.castSucc
    · simpa [Fin.last_add_one] using h (Fin.last m)
  · rintro ⟨h1, h2⟩ t
    induction t using Fin.lastCases with
    | last => rwa [Fin.last_add_one]
    | cast i => rw [Fin.coeSucc_eq_succ]; exact h1 i

lemma cyc_rec (k m : ℕ) :
    Nat.card (Cyc k (m + 1)) + Nat.card (Cyc k m) = Nat.card (Path k (m + 1)) := by
  classical
  have h1 : Nat.card (Cyc k (m + 1))
      = Nat.card {y : Path k (m + 1) // y.1 (Fin.last (m + 1)) ≠ y.1 0} :=
    Nat.card_congr ((Equiv.subtypeEquivRight fun x => cyc_iff x).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Fin (m + 2) → Fin k =>
        ∀ i : Fin (m + 1), x i.castSucc ≠ x i.succ) (fun x => x (Fin.last (m + 1)) ≠ x 0)).symm)
  have h2 : Nat.card (Cyc k m)
      = Nat.card {y : Path k (m + 1) // ¬ y.1 (Fin.last (m + 1)) ≠ y.1 0} := by
    have z : ∀ x : Fin (m + 2) → Fin k, x 0 = (Fin.init x : Fin (m + 1) → Fin k) 0 :=
      fun x => rfl
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨Fin.snoc x.1 (x.1 0), fun i => ?_⟩, ?_⟩
        invFun := fun y => ⟨Fin.init y.1.1, (cyc_iff _).mpr ⟨fun i => ?_, ?_⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact Fin.init_snoc (α := fun _ => Fin k) _ _
        right_inv := fun y => ?_ }
    · have hx := (cyc_iff _).mp x.2
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hx.2
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hx.1 i
    · rw [not_not]
      change (Fin.snoc x.1 (x.1 0) : Fin (m + 2) → Fin k) (Fin.last (m + 1))
        = (Fin.snoc x.1 (x.1 0) : Fin (m + 2) → Fin k) 0
      rw [z (Fin.snoc x.1 (x.1 0)), Fin.init_snoc, Fin.snoc_last]
    · have := y.1.2 i.castSucc
      rw [Fin.succ_castSucc] at this
      exact this
    · have hl := not_not.mp y.2
      have := y.1.2 (Fin.last m)
      rw [Fin.succ_last, hl] at this
      exact this
    · apply Subtype.ext
      apply Subtype.ext
      have hl := not_not.mp y.2
      change Fin.snoc (Fin.init y.1.1) (y.1.1 0) = y.1.1
      rw [← hl]
      exact Fin.snoc_init_self _
  have : Finite (Path k (m + 1)) := inferInstance
  rw [h1, h2, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]

lemma P_formula (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    (Nat.card (Cyc k m) : ℤ) = ((k : ℤ) - 1) ^ (m + 1) + (-1) ^ (m + 1) * ((k : ℤ) - 1) := by
  induction m with
  | zero =>
    have : IsEmpty (Cyc k 0) :=
      ⟨fun x => x.2 0 (congrArg x.1 (Subsingleton.elim (α := Fin 1) _ _))⟩
    rw [Nat.card_of_isEmpty]
    simp
  | succ m ih =>
    have h := cyc_rec k m
    rw [card_path] at h
    have h' : (Nat.card (Cyc k (m + 1)) : ℤ) + Nat.card (Cyc k m)
        = k * ((k : ℤ) - 1) ^ (m + 1) := by
      have := congrArg (Nat.cast : ℕ → ℤ) h
      push_cast [Nat.cast_sub hk] at this
      exact this
    rw [eq_sub_of_add_eq h', ih]
    ring

lemma P_eq (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (P k d : ℤ) = ((k : ℤ) - 1) ^ d + (-1) ^ d * ((k : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact P_formula k hk m

/-- The proper colourings of the necklace. -/
def Proper (n k : ℕ) : SubMulAction (Rot n) (Colouring n k) where
  carrier := {f | ∀ i, f i ≠ f (i + 1)}
  smul_mem' g f hf := by
    intro i
    have h : ∀ j : ZMod n, g • j + 1 = g • (j + 1) := by
      intro j
      obtain ⟨_, m, rfl⟩ := g
      change (r n ^ m) j + 1 = (r n ^ m) (j + 1)
      have : r n ^ m = Equiv.addRight (m : ZMod n) := by
        unfold r
        rw [Equiv.zsmul_addRight, zsmul_one]
      rw [this]
      simp only [Equiv.coe_addRight]
      ring
    rw [smul_colouring, smul_colouring]
    have inv : ∀ j : ZMod n, g⁻¹ • (j + 1) = g⁻¹ • j + 1 := by
      intro j
      rw [inv_smul_eq_iff, ← h, smul_inv_smul]
    rw [inv]
    exact hf _

lemma fixed_Proper (n k : ℕ) [NeZero n] (g : Rot n) :
    Nat.card (fixedBy (Proper n k) g) = P k (n / orderOf g) := by
  have he : orderOf g ∣ n := by
    have := orderOf_dvd_natCard g
    rwa [card_rot] at this
  set d := n / orderOf g with hddef
  have hd : d ∣ n := Nat.div_dvd_of_dvd he
  have : NeZero d := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) he)
    (Nat.pos_of_dvd_of_pos he (NeZero.pos n))).ne'⟩
  have prop (h : Colouring d k) :
      (∀ i, pull hd h i ≠ pull hd h (i + 1)) ↔ ∀ t, h t ≠ h (t + 1) := by
    constructor
    · intro H t
      obtain ⟨i, rfl⟩ := ZMod.castHom_surjective hd t
      have := H i
      simpa only [pull, map_add, map_one] using this
    · intro H i
      simpa only [pull, map_add, map_one] using H (ZMod.castHom hd (ZMod d) i)
  let φ : {x : ZMod d → Fin k // ∀ t, x t ≠ x (t + 1)} → fixedBy (Proper n k) g := fun h =>
    ⟨⟨pull hd h.1, (prop h.1).mpr h.2⟩,
      Subtype.ext ((fixed_iff_gen g _).mpr ((fixed_iff_pull hd _).mpr ⟨h.1, rfl⟩))⟩
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)).symm
  · intro a b hab
    exact Subtype.ext (pull_inj hd (congrArg (fun y => (y.1 : Proper n k).1) hab))
  · rintro ⟨⟨f, hf⟩, hfix⟩
    have : g • f = f := congrArg Subtype.val hfix
    obtain ⟨h, rfl⟩ := (fixed_iff_pull hd _).mp ((fixed_iff_gen g _).mp this)
    exact ⟨⟨h, (prop h).mp hf⟩, rfl⟩

lemma proper_orbits (n k : ℕ) [NeZero n] :
    (Nat.card (orbitRel.Quotient (Rot n) (Proper n k)) : ℚ)
      = 1 / n * ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (P k d : ℚ) := by
  have : Finite (Proper n k) := Subtype.finite
  rw [burnside (Proper n k) (fun e => (P k (n / e) : ℚ)) (fun g => by rw [fixed_Proper])]
  congr 1
  rw [← Nat.sum_div_divisors n fun d => (Nat.totient (n / d) : ℚ) * (P k d : ℚ)]
  refine sum_congr rfl fun e he => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (NeZero.ne n)]

/-- x.grp.actions.colourings.16.solution: the number `P(d)` of proper cyclic sequences, the number of
proper colourings up to rotation, and its values `6` and `14`. -/
theorem colourings16 :
    (∀ k d : ℕ, 1 ≤ k → 1 ≤ d →
      (P k d : ℤ) = ((k : ℤ) - 1) ^ d + (-1) ^ d * ((k : ℤ) - 1)) ∧
    (∀ (n k : ℕ) [NeZero n], 2 ≤ n → 1 ≤ k →
      (Nat.card (orbitRel.Quotient (Rot n) (Proper n k)) : ℚ)
        = 1 / n * ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (P k d : ℚ)) ∧
    Nat.card (orbitRel.Quotient (Rot 4) (Proper 4 3)) = 6 ∧
    Nat.card (orbitRel.Quotient (Rot 6) (Proper 6 3)) = 14 := by
  have val : ∀ d v : ℕ, 1 ≤ d → (2 : ℤ) ^ d + (-1) ^ d * 2 = v → P 3 d = v := by
    intro d v hd h
    have := P_eq 3 d (by norm_num) hd
    rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num, h] at this
    exact_mod_cast this
  have p1 := val 1 0 (by norm_num) (by norm_num)
  have p2 := val 2 6 (by norm_num) (by norm_num)
  have p3 := val 3 6 (by norm_num) (by norm_num)
  have p4 := val 4 18 (by norm_num) (by norm_num)
  have p6 := val 6 66 (by norm_num) (by norm_num)
  refine ⟨P_eq, fun n k _ _ _ => proper_orbits n k, ?_, ?_⟩
  · have h := proper_orbits 4 3
    rw [show Nat.divisors 4 = {1, 2, 4} by decide, sum_insert (by decide),
      sum_pair (by decide), p1, p2, p4, show Nat.totient (4 / 2) = 1 by decide,
      show Nat.totient (4 / 4) = 1 by decide] at h
    norm_num at h
    exact_mod_cast h
  · have h := proper_orbits 6 3
    rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_pair (by decide), p1, p2, p3, p6,
      show Nat.totient (6 / 2) = 2 by decide, show Nat.totient (6 / 3) = 1 by decide,
      show Nat.totient (6 / 6) = 1 by decide] at h
    norm_num at h
    exact_mod_cast h

/-! ### The fixed point congruence -/

/-- x.grp.actions.fixed-point-congruence.01.solution -/
theorem fpc01 (p n : ℕ) (hp : p.Prime) (G : Type*) [Group G] (hG : Nat.card G = p ^ n)
    (X : Type*) [MulAction G X] [Finite X] :
    p ∣ Nat.card X ↔ p ∣ Nat.card (fixedPoints G X) := by
  have : Fact p.Prime := ⟨hp⟩
  exact ((IsPGroup.of_card hG).card_modEq_card_fixedPoints X).dvd_iff dvd_rfl

/-- x.grp.actions.fixed-point-congruence.04.solution: the missing step, and the claim it completes. -/
theorem fpc04 (p n : ℕ) (hp : p.Prime) (G : Type*) [Group G] (hG : Nat.card G = p ^ n)
    (X : Type*) [MulAction G X] [Finite X] :
    (∀ x : X, Nat.card (orbit G x) ∣ p ^ n ∧
      (1 < Nat.card (orbit G x) → p ∣ Nat.card (orbit G x))) ∧
    (¬ p ∣ Nat.card X → ∃ x : X, ∀ g : G, g • x = x) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro x
    have div : Nat.card (orbit G x) ∣ p ^ n := by
      rw [← hG, Nat.card_congr (orbitEquivQuotientStabilizer G x), ← Subgroup.index_eq_card]
      exact Subgroup.index_dvd_card _
    refine ⟨div, fun h => ?_⟩
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp div
    rw [ht] at h ⊢
    exact dvd_pow_self p (by rintro rfl; simp at h)
  · intro h
    obtain ⟨x, hx⟩ := (IsPGroup.of_card hG).nonempty_fixed_point_of_prime_not_dvd_card X h
    exact ⟨x, hx⟩

/-- x.grp.actions.fixed-point-congruence.06.solution: the fixed strings under cyclic shift, Fermat's
congruence, and the count of the classes of non-constant strings. -/
theorem fpc06 (p a : ℕ) (hp : p.Prime) (_ha : 0 < a) :
    Nat.card (Rot p) = p ∧ Nat.card (Colouring p a) = a ^ p ∧
    (∀ w : Colouring p a, (∀ g : Rot p, g • w = w) ↔ ∀ i j, w i = w j) ∧
    Nat.card (fixedPoints (Rot p) (Colouring p a)) = a ∧
    a ^ p ≡ a [MOD p] ∧
    (∀ w : Colouring p a, (¬ ∀ i j, w i = w j) → Nat.card (orbit (Rot p) w) = p) ∧
    {q : orbitRel.Quotient (Rot p) (Colouring p a) |
      ∃ w, (¬ ∀ i j, w i = w j) ∧ Quotient.mk'' w = q}.ncard = (a ^ p - a) / p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have fixed : ∀ w : Colouring p a, (∀ g : Rot p, g • w = w) ↔ ∀ i j, w i = w j := by
    intro w
    constructor
    · intro h
      have step (i : ZMod p) (m : ℕ) : w (i - m) = w i := by
        have := gen_smul_apply m w i
        rw [h] at this
        exact this.symm
      intro i j
      have := step i (i - j).val
      rw [ZMod.natCast_zmod_val, sub_sub_cancel] at this
      exact this.symm
    · intro h g
      funext i
      exact h _ _
  have cardR : Nat.card (Rot p) = p := card_rot
  have cardX : Nat.card (Colouring p a) = a ^ p := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have cardF : Nat.card (fixedPoints (Rot p) (Colouring p a)) = a := by
    let φ : Fin a → fixedPoints (Rot p) (Colouring p a) := fun c =>
      ⟨fun _ => c, (fixed _).mpr fun _ _ => rfl⟩
    have bij : Function.Bijective φ := by
      constructor
      · intro c c' h
        exact congrFun (congrArg Subtype.val h) 0
      · rintro ⟨w, hw⟩
        exact ⟨w 0, Subtype.ext (funext fun i => (fixed w).mp hw 0 i)⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ bij), Nat.card_fin]
  have size : ∀ w : Colouring p a, (¬ ∀ i j, w i = w j) → Nat.card (orbit (Rot p) w) = p := by
    intro w hw
    rw [orbit_size]
    refine (hp.eq_one_or_self_of_dvd _ (period_dvd w)).resolve_left fun h1 => hw ?_
    refine (fixed w).mp fun g => ?_
    have : stabilizer (Rot p) w = ⊤ := Subgroup.index_eq_one.mp h1
    exact (this ▸ Subgroup.mem_top g : g ∈ stabilizer (Rot p) w)
  have modeq : a ^ p ≡ a [MOD p] := by
    have h := (IsPGroup.of_card (p := p) (n := 1) (G := Rot p)
      (by rw [cardR, pow_one])).card_modEq_card_fixedPoints (Colouring p a)
    rwa [cardX, cardF] at h
  refine ⟨cardR, cardX, fixed, cardF, modeq, size, ?_⟩
  have h := count_orbits (G := Rot p) (X := Colouring p a) {w | ¬ ∀ i j, w i = w j} p
    (fun g w hw hc => hw <| by
      have key : g⁻¹ • g • w = g • w := (fixed (g • w)).mpr hc g⁻¹
      rw [inv_smul_smul] at key
      rw [key]
      exact hc)
    size
  have compl : {w : Colouring p a | ¬ ∀ i j, w i = w j}.ncard = a ^ p - a := by
    have : {w : Colouring p a | ¬ ∀ i j, w i = w j} = (fixedPoints (Rot p) (Colouring p a))ᶜ := by
      ext w
      exact not_congr (fixed w).symm
    rw [this, Set.ncard_compl, cardX, ← Nat.card_coe_set_eq, cardF]
  rw [compl] at h
  change _ = (a ^ p - a) / p
  rw [← h, Nat.mul_div_cancel _ hp.pos]
  rfl

/-! ### The colourings of the corners of a square -/

/-- Black (`1`) and white (`0`) colourings of the four corners `0, 1, 2, 3` of a square. -/
def Sq := ZMod 4 → Fin 2

instance : DecidableEq Sq := inferInstanceAs (DecidableEq (ZMod 4 → Fin 2))
instance : Fintype Sq := inferInstanceAs (Fintype (ZMod 4 → Fin 2))

def white : Sq := fun _ => 0
def black : Sq := fun _ => 1

/-- The action of `D4`: `r j` turns the square and `sr j` reflects it. -/
def sqSmul (g : DihedralGroup 4) (f : Sq) : Sq := fun x =>
  match g with
  | .r j => f (x + j)
  | .sr j => f (j - x)

instance : MulAction (DihedralGroup 4) Sq where
  smul := sqSmul
  one_smul f := by
    funext x
    change f (x + 0) = f x
    rw [add_zero]
  mul_smul := by unfold HSMul.hSMul instHSMul; decide

/-- The rotation group `C4 = ⟨r⟩`. -/
abbrev C4 : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 1)

def orbC (f : Sq) : Finset Sq := univ.image fun j : ZMod 4 => DihedralGroup.r j • f
def orbD (f : Sq) : Finset Sq := univ.image fun g : DihedralGroup 4 => g • f

lemma mem_C4 (g : DihedralGroup 4) : g ∈ C4 ↔ ∃ j, g = DihedralGroup.r j := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, DihedralGroup.r_one_zpow k⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(j.val : ℤ), by simp⟩

lemma coe_orbC (f : Sq) : (orbC f : Set Sq) = orbit C4 f := by
  ext y
  simp only [orbC, coe_image, coe_univ, Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨_, (mem_C4 _).mpr ⟨j, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_C4 g).mp hg
    exact ⟨j, rfl⟩

lemma coe_orbD (f : Sq) : (orbD f : Set Sq) = orbit (DihedralGroup 4) f := by
  unfold orbD
  rw [coe_image, coe_univ, Set.image_univ]
  rfl

/-- x.grp.actions.fixed-point-congruence.03.solution: orbit sizes `1, 1, 2, 4, 4, 4` under both
groups, the same orbits, the two fixed colourings, and the colourings fixed by `r²` and by a diagonal
reflection. -/
theorem fpc03 :
    Fintype.card Sq = 16 ∧
    (∀ f : Sq, (orbC f : Set Sq) = orbit C4 f) ∧
    (∀ f : Sq, (orbD f : Set Sq) = orbit (DihedralGroup 4) f) ∧
    (univ.image orbC).val.map card = {1, 1, 2, 4, 4, 4} ∧
    (univ.image orbD).val.map card = {1, 1, 2, 4, 4, 4} ∧
    (∀ f : Sq, orbit (DihedralGroup 4) f = orbit C4 f) ∧
    (∀ f : Sq, (∀ g ∈ C4, g • f = f) ↔ f = white ∨ f = black) ∧
    (∀ f : Sq, (∀ g : DihedralGroup 4, g • f = f) ↔ f = white ∨ f = black) ∧
    (univ.filter fun f : Sq => ∀ g : DihedralGroup 4, g • f = f).card = 2 ∧
    2 ∣ 16 - 2 ∧
    (∀ f : Sq, DihedralGroup.r (2 : ZMod 4) • f = f ↔
      (f : ZMod 4 → Fin 2) 0 = (f : ZMod 4 → Fin 2) 2 ∧
      (f : ZMod 4 → Fin 2) 1 = (f : ZMod 4 → Fin 2) 3) ∧
    (univ.filter fun f : Sq => DihedralGroup.r (2 : ZMod 4) • f = f).card = 4 ∧
    (∀ f : Sq, DihedralGroup.sr (0 : ZMod 4) • f = f ↔
      (f : ZMod 4 → Fin 2) 1 = (f : ZMod 4 → Fin 2) 3) ∧
    (univ.filter fun f : Sq => DihedralGroup.sr (0 : ZMod 4) • f = f).card = 8 := by
  have same : ∀ f : Sq, orbD f = orbC f := by decide
  have fixC : ∀ f : Sq, (∀ j : ZMod 4, DihedralGroup.r j • f = f) ↔
      f = white ∨ f = black := by decide
  have fixD : ∀ f : Sq, (∀ g : DihedralGroup 4, g • f = f) ↔
      f = white ∨ f = black := by decide
  refine ⟨rfl, coe_orbC, coe_orbD, by decide, by decide, fun f => ?_, fun f => ?_, fixD,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [← coe_orbC, ← coe_orbD, same]
  · rw [← fixC]
    constructor
    · exact fun h j => h _ ((mem_C4 _).mpr ⟨j, rfl⟩)
    · intro h g hg
      obtain ⟨j, rfl⟩ := (mem_C4 g).mp hg
      exact h j

/-! ### A group of order 27 acting on ten points -/

/-- An action on `A` without fixed points, with `m` fixed points added. -/
lemma add_fixed {G A : Type*} [Group G] [Finite A] (ρ : G →* Equiv.Perm A)
    (hρ : ∀ a, ∃ g, ρ g a ≠ a) (m : ℕ) (hm : Nat.card A + m = 10) :
    ∃ φ : G →* Equiv.Perm (Fin 10), Nat.card {x // ∀ g, φ g x = x} = m := by
  have card : Nat.card (A ⊕ Fin m) = 10 := by rw [Nat.card_sum, Nat.card_fin, hm]
  have e : A ⊕ Fin m ≃ Fin 10 := Finite.equivFinOfCardEq card
  let ψ : G →* Equiv.Perm (A ⊕ Fin m) := (Equiv.Perm.sumCongrHom A (Fin m)).comp (ρ.prod 1)
  refine ⟨(Equiv.permCongrHom e).toMonoidHom.comp ψ, ?_⟩
  have fix : ∀ s : A ⊕ Fin m, (∀ g, ψ g s = s) ↔ ∃ i, Sum.inr i = s := by
    rintro (a | i)
    · obtain ⟨g, hg⟩ := hρ a
      constructor
      · intro h
        exact absurd (Sum.inl_injective (h g)) hg
      · rintro ⟨i, hi⟩
        cases hi
    · exact ⟨fun _ => ⟨i, rfl⟩, fun _ _ => rfl⟩
  have E : {s : A ⊕ Fin m // ∀ g, ψ g s = s} ≃
      {x : Fin 10 // ∀ g, ((Equiv.permCongrHom e).toMonoidHom.comp ψ) g x = x} :=
    e.subtypeEquiv fun s => forall_congr' fun g => by
      change _ ↔ e (ψ g (e.symm (e s))) = e s
      rw [e.symm_apply_apply, e.apply_eq_iff_eq]
  rw [← Nat.card_congr E, Nat.card_congr (Equiv.subtypeEquivRight fix)]
  have : Nat.card (Set.range (Sum.inr : Fin m → A ⊕ Fin m)) = m := by
    rw [Nat.card_range_of_injective Sum.inr_injective, Nat.card_fin]
  exact this

lemma coset_moves {G : Type*} [Group G] (M : Subgroup G) (h : M.index ≠ 1) (q : G ⧸ M) :
    ∃ g : G, g • q ≠ q := by
  by_contra hc
  push Not at hc
  apply h
  rw [Subgroup.index_eq_card, Nat.card_eq_one_iff_unique]
  have all : ∀ y : G ⧸ M, y = q := fun y => by
    obtain ⟨g, rfl⟩ := exists_smul_eq G q y
    exact hc g
  exact ⟨⟨fun a b => (all a).trans (all b).symm⟩, ⟨q⟩⟩

/-- x.grp.actions.fixed-point-congruence.05.solution: for every group of order `27` the possible
numbers of fixed points on ten points are `1, 4, 7, 10`, and each occurs. -/
theorem fpc05 (G : Type*) [Group G] (hG : Nat.card G = 27) :
    (∀ (X : Type*) [MulAction G X] [Finite X], Nat.card X = 10 →
      Nat.card (fixedPoints G X) = 1 ∨ Nat.card (fixedPoints G X) = 4 ∨
      Nat.card (fixedPoints G X) = 7 ∨ Nat.card (fixedPoints G X) = 10) ∧
    (∀ f : ℕ, f = 1 ∨ f = 4 ∨ f = 7 ∨ f = 10 →
      ∃ φ : G →* Equiv.Perm (Fin 10), Nat.card {x // ∀ g, φ g x = x} = f) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  constructor
  · intro X _ _ hX
    have mod := (IsPGroup.of_card (p := 3) (n := 3) (G := G)
      (by rw [hG]; norm_num)).card_modEq_card_fixedPoints X
    have le : Nat.card (fixedPoints G X) ≤ Nat.card X :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rw [hX] at mod le
    unfold Nat.ModEq at mod
    omega
  · intro f hf
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 1)
      (by rw [hG]; norm_num)
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 2)
      (by rw [hG]; norm_num)
    have iK : K.index = 9 := by
      have := K.card_mul_index
      rw [hK, hG] at this
      omega
    have iM : M.index = 3 := by
      have := M.card_mul_index
      rw [hM, hG] at this
      omega
    have cK : Nat.card (G ⧸ K) = 9 := by rw [← Subgroup.index_eq_card, iK]
    have cM : Nat.card (G ⧸ M) = 3 := by rw [← Subgroup.index_eq_card, iM]
    have mM := coset_moves M (by omega)
    rcases hf with rfl | rfl | rfl | rfl
    · exact add_fixed (toPermHom G (G ⧸ K)) (coset_moves K (by omega)) 1 (by rw [cK])
    · refine add_fixed ((Equiv.Perm.sumCongrHom (G ⧸ M) (G ⧸ M)).comp
        ((toPermHom G (G ⧸ M)).prod (toPermHom G (G ⧸ M)))) ?_ 4 (by rw [Nat.card_sum, cM])
      rintro (q | q)
      · obtain ⟨g, hg⟩ := mM q
        exact ⟨g, fun h => hg (Sum.inl_injective h)⟩
      · obtain ⟨g, hg⟩ := mM q
        exact ⟨g, fun h => hg (Sum.inr_injective h)⟩
    · exact add_fixed (toPermHom G (G ⧸ M)) mM 7 (by rw [cM])
    · exact add_fixed (A := Fin 0) (1 : G →* Equiv.Perm (Fin 0)) (fun a => a.elim0) 10 (by simp)

set_option maxRecDepth 20000 in
/-- x.grp.actions.fixed-point-congruence.05.solution: the permutations of ten points named in the
answer, their orders and their numbers of fixed points. -/
theorem fpc05_permutations :
    let a : Equiv.Perm (Fin 10) := List.formPerm [0, 1, 2]
    let b : Equiv.Perm (Fin 10) := List.formPerm [0, 1, 2] * List.formPerm [3, 4, 5]
    let c : Equiv.Perm (Fin 10) := List.formPerm [0, 1, 2, 3, 4, 5, 6, 7, 8]
    let d : Equiv.Perm (Fin 10) :=
      List.formPerm [0, 1, 2] * List.formPerm [3, 4, 5] * List.formPerm [6, 7, 8]
    (Fintype.card {x : Fin 10 // (1 : Equiv.Perm (Fin 10)) x = x} = 10) ∧
    (orderOf a = 3 ∧ Fintype.card {x // a x = x} = 7) ∧
    (orderOf b = 3 ∧ Fintype.card {x // b x = x} = 4) ∧
    (orderOf c = 9 ∧ Fintype.card {x // c x = x} = 1 ∧ c 9 = 9) ∧
    orderOf d = 3 ∧ d ^ 27 = 1 ∧ Fintype.card {x // d x = x} = 1 := by
  intro a b c d
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : orderOf d = 3 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨by decide, ⟨orderOf_eq_prime (by decide) (by decide), by decide⟩,
    ⟨orderOf_eq_prime (by decide) (by decide), by decide⟩,
    ⟨orderOf_eq_prime_pow (p := 3) (n := 1) (by decide) (by decide), by decide, by decide⟩,
    hd, by decide, by decide⟩

end Arche.Lessons.Sol.L3.B09
