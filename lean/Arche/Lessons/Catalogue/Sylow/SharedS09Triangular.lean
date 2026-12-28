import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # The triangular permutations of `p ^ k` points

The points are `0, …, p ^ k - 1`, written by their `k` digits in base `p`, leading digit first.
This file has the group `W_k`, its block form and its wreath product structure. -/

namespace Arche.Lessons.Catalogue.Sylow.SharedS09Triangular

open Equiv Subgroup

variable (p : ℕ) [hp : Fact p.Prime]

/-- A residue modulo `p` as one of the numbers `0, …, p - 1`. -/
def residue : ZMod p ≃ Fin p where
  toFun t := ⟨t.val, t.val_lt⟩
  invFun i := (i : ℕ)
  left_inv t := ZMod.natCast_zmod_val t
  right_inv i := Fin.ext (ZMod.val_cast_of_lt i.2)

/-- The point `t p ^ m + y` of block `t`. -/
def pt (m : ℕ) : ZMod p × Fin (p ^ m) ≃ Fin (p ^ (m + 1)) :=
  ((residue p).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (pow_succ' p m).symm))

lemma pt_val (m : ℕ) (t : ZMod p) (y : Fin (p ^ m)) :
    (pt p m (t, y) : ℕ) = t.val * p ^ m + y := by
  change (y : ℕ) + p ^ m * t.val = _
  ring

/-- The digits of a point in base `p`, leading digit first. -/
def digits : (k : ℕ) → Fin (p ^ k) ≃ (Fin k → ZMod p)
  | 0 => (finCongr (pow_zero p)).trans (Equiv.ofUnique _ _)
  | m + 1 => (pt p m).symm.trans
      (((Equiv.refl _).prodCongr (digits m)).trans (Fin.consEquiv fun _ => ZMod p))

lemma digits_pt (m : ℕ) (t : ZMod p) (y : Fin (p ^ m)) :
    digits p (m + 1) (pt p m (t, y)) = Fin.cons t (digits p m y) := by
  change Fin.cons (α := fun _ => ZMod p) ((pt p m).symm (pt p m (t, y))).1
    (digits p m ((pt p m).symm (pt p m (t, y))).2) = _
  rw [Equiv.symm_apply_apply]

/-- `x = x₁ p ^ (k - 1) + … + x_k`. -/
theorem digits_sum (k : ℕ) (x : Fin (p ^ k)) :
    (x : ℕ) = ∑ j : Fin k, (digits p k x j).val * p ^ (k - 1 - j) := by
  induction k with
  | zero =>
    have := x.2
    simp only [pow_zero] at this
    simp; omega
  | succ m ih =>
    obtain ⟨⟨t, y⟩, rfl⟩ := (pt p m).surjective x
    rw [digits_pt, pt_val, Fin.sum_univ_succ, ih y]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    omega

variable {p}

/-- `g` is the triangular map with data `f`: it adds to the digit `x_j` the value of `f_j` at the
digits before `x_j`. -/
def HasData {k : ℕ} (g : Perm (Fin (p ^ k))) (f : (j : Fin k) → (Fin j → ZMod p) → ZMod p) :
    Prop :=
  ∀ x j, digits p k (g x) j =
    digits p k x j + f j fun i => digits p k x (Fin.castLE j.2.le i)

/-- Two points have the same digits before place `j`. -/
def Agree {k : ℕ} (j : ℕ) (x y : Fin (p ^ k)) : Prop :=
  ∀ i : Fin k, (i : ℕ) < j → digits p k x i = digits p k y i

/-- The point with given digits before place `j` and zeros from there on. -/
def pad {k : ℕ} (j : Fin k) (z : Fin j → ZMod p) : Fin (p ^ k) :=
  (digits p k).symm fun i => if h : (i : ℕ) < j then z ⟨i, h⟩ else 0

lemma digits_pad {k : ℕ} (j : Fin k) (z : Fin j → ZMod p) (i : Fin j) :
    digits p k (pad j z) (Fin.castLE j.2.le i) = z i := by
  rw [pad, Equiv.apply_symm_apply, dite_eq_left (show ((Fin.castLE j.2.le i : Fin k) : ℕ) < j from i.2)]
  rfl

/-- A permutation is triangular when what it adds to a digit depends only on the digits before. -/
lemma hasData_iff {k : ℕ} (g : Perm (Fin (p ^ k))) :
    (∃ f, HasData g f) ↔ ∀ (j : Fin k) (x y : Fin (p ^ k)), Agree j x y →
      digits p k (g x) j - digits p k x j = digits p k (g y) j - digits p k y j := by
  constructor
  · rintro ⟨f, h⟩ j x y e
    rw [h x j, h y j, add_sub_cancel_left, add_sub_cancel_left]
    congr 1
    exact funext fun i => e _ i.2
  · intro h
    refine ⟨fun j z => digits p k (g (pad j z)) j - digits p k (pad j z) j, fun x j => ?_⟩
    have e := h j x (pad j fun i => digits p k x (Fin.castLE j.2.le i)) fun i hi => ?_
    · exact (add_eq_of_eq_sub' e.symm).symm.trans rfl
    exact (digits_pad j (fun i => digits p k x (Fin.castLE j.2.le i)) ⟨i, hi⟩).symm

lemma agree_apply {k : ℕ} {g : Perm (Fin (p ^ k))}
    (h : ∀ (j : Fin k) (x y : Fin (p ^ k)), Agree j x y →
      digits p k (g x) j - digits p k x j = digits p k (g y) j - digits p k y j)
    {j : ℕ} {x y : Fin (p ^ k)} (e : Agree j x y) : Agree j (g x) (g y) := by
  intro i hi
  have := h i x y fun l hl => e l (hl.trans hi)
  rw [e i hi] at this
  exact sub_left_injective this

/-- The digits of `x` are recovered in turn from those of its image. -/
lemma recover {k : ℕ} (F : Fin (p ^ k) → Fin (p ^ k))
    (h : ∀ (j : Fin k) (x y : Fin (p ^ k)), Agree j x y →
      digits p k (F x) j - digits p k x j = digits p k (F y) j - digits p k y j)
    {j : ℕ} {x y : Fin (p ^ k)} (e : Agree j (F x) (F y)) : Agree j x y := by
  have key : ∀ n, ∀ i : Fin k, (i : ℕ) = n → (i : ℕ) < j → digits p k x i = digits p k y i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hn hi
      have := h i x y fun l hl => ih l (hn ▸ hl) l rfl (hl.trans hi)
      rw [e i hi] at this
      exact sub_right_injective this
  exact fun i hi => key i i rfl hi

variable (p) in
/-- The group `W_k` of the triangular permutations of `p ^ k` points. -/
def W (k : ℕ) : Subgroup (Perm (Fin (p ^ k))) where
  carrier := {g | ∃ f, HasData g f}
  mul_mem' {g h} hg hh := by
    have hg := (hasData_iff g).mp hg
    have hh := (hasData_iff h).mp hh
    refine (hasData_iff _).mpr fun j x y e => ?_
    have h1 := hg j _ _ (agree_apply hh e)
    have h2 := hh j x y e
    rw [Perm.mul_apply, Perm.mul_apply]
    linear_combination h1 + h2
  one_mem' := (hasData_iff _).mpr fun j x y _ => by simp
  inv_mem' {g} hg := by
    have hg := (hasData_iff g).mp hg
    refine (hasData_iff _).mpr fun j x y e => ?_
    have e' : Agree j (g⁻¹ x) (g⁻¹ y) := recover g hg (by
      rwa [show g (g⁻¹ x) = x from g.apply_symm_apply x,
        show g (g⁻¹ y) = y from g.apply_symm_apply y])
    have h1 := hg j _ _ e'
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x,
      show g (g⁻¹ y) = y from g.apply_symm_apply y] at h1
    linear_combination -h1

lemma mem_W {k : ℕ} {g : Perm (Fin (p ^ k))} : g ∈ W p k ↔ ∃ f, HasData g f := Iff.rfl

/-- Every choice of data gives a permutation, and only one. -/
theorem data_exists {k : ℕ} (f : (j : Fin k) → (Fin j → ZMod p) → ZMod p) :
    ∃! g : Perm (Fin (p ^ k)), HasData g f := by
  let F : Fin (p ^ k) → Fin (p ^ k) := fun x => (digits p k).symm fun j =>
    digits p k x j + f j fun i => digits p k x (Fin.castLE j.2.le i)
  have hF (x j) : digits p k (F x) j =
      digits p k x j + f j fun i => digits p k x (Fin.castLE j.2.le i) := by
    simp only [F, Equiv.apply_symm_apply]
  have hi : Function.Injective F := by
    intro x y h
    apply (digits p k).injective
    refine funext fun j => recover F (fun j x y e => ?_) (j := k) (fun i _ => by rw [h]) j j.2
    rw [hF, hF, add_sub_cancel_left, add_sub_cancel_left]
    congr 1
    exact funext fun i => e _ i.2
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hi), hF, fun g hg => ?_⟩
  refine Equiv.ext fun x => (digits p k).injective (funext fun j => ?_)
  rw [hg x j]
  exact (hF x j).symm

/-- A triangular map determines its data. -/
theorem data_unique {k : ℕ} {g : Perm (Fin (p ^ k))}
    {f f' : (j : Fin k) → (Fin j → ZMod p) → ZMod p} (h : HasData g f) (h' : HasData g f') :
    f = f' := by
  funext j z
  have e := (h (pad j z) j).symm.trans (h' (pad j z) j)
  have e' := add_left_cancel e
  rwa [show (fun i => digits p k (pad j z) (Fin.castLE j.2.le i)) = z from
    funext (digits_pad j z)] at e'

/-- The triangular maps correspond to their data. -/
noncomputable def dataEquiv (k : ℕ) : ((j : Fin k) → (Fin j → ZMod p) → ZMod p) ≃ W p k :=
  Equiv.ofBijective (fun f => ⟨(data_exists f).choose, f, (data_exists f).choose_spec.1⟩)
    ⟨fun f f' h => by
      have h1 := (data_exists f).choose_spec.1
      have h2 := (data_exists f').choose_spec.1
      have e : (data_exists f).choose = (data_exists f').choose := congrArg Subtype.val h
      rw [← e] at h2
      exact data_unique h1 h2,
    fun g => by
      obtain ⟨f, hf⟩ := g.2
      exact ⟨f, Subtype.ext ((data_exists f).choose_spec.2 _ hf).symm⟩⟩

/-! ### The block form -/

/-- `g` carries block `t` onto block `t + u` by `h t`. -/
def HasBlocks {m : ℕ} (g : Perm (Fin (p ^ (m + 1)))) (u : ZMod p) (h : ZMod p → W p m) : Prop :=
  ∀ t y, g (pt p m (t, y)) = pt p m (t + u, (h t : Perm (Fin (p ^ m))) y)

/-- `W_k` consists of the permutations that shift the blocks cyclically and act from block to
block by elements of `W_{k-1}`. -/
theorem mem_iff_blocks {m : ℕ} (g : Perm (Fin (p ^ (m + 1)))) :
    g ∈ W p (m + 1) ↔ ∃ u h, HasBlocks g u h := by
  constructor
  · rintro ⟨f, hf⟩
    -- the map on block `t` has the data `f_{j+1}(t, ·)`
    let f' (t : ZMod p) (j : Fin m) (z : Fin j → ZMod p) : ZMod p :=
      f j.succ (Fin.cons (α := fun _ => ZMod p) t z)
    choose h hh _ using fun t => data_exists (f' t)
    refine ⟨f 0 fun i => i.elim0, fun t => ⟨h t, f' t, hh t⟩, fun t y => ?_⟩
    apply (digits p (m + 1)).injective
    rw [digits_pt]
    funext j
    rw [hf, digits_pt]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.cons_zero, Fin.cons_zero]
      congr 1
      exact congrArg (f 0) (funext fun i => i.elim0)
    · rw [Fin.cons_succ, Fin.cons_succ, hh t y j]
      congr 1
      refine congrArg (f j.succ) (funext fun i => ?_)
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · rfl
  · rintro ⟨u, h, hb⟩
    refine (hasData_iff g).mpr fun j x x' e => ?_
    obtain ⟨⟨t, y⟩, rfl⟩ := (pt p m).surjective x
    obtain ⟨⟨t', y'⟩, rfl⟩ := (pt p m).surjective x'
    rw [hb, hb]
    simp only [Agree, digits_pt] at e ⊢
    revert e
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _
      simp only [Fin.cons_zero, add_sub_cancel_left]
    · intro e
      obtain rfl : t = t' := by simpa using e 0 (by simp)
      simp only [Fin.cons_succ]
      refine (hasData_iff _).mp (h t).2 j y y' fun i hi => ?_
      simpa using e i.succ (by simpa using hi)

/-! ### The wreath product -/

/-- `ℤ/p`, written multiplicatively. -/
abbrev Cp (p : ℕ) := Multiplicative (ZMod p)

/-- The points as pairs (point of a block, block). -/
def pairs (m : ℕ) : Fin (p ^ m) × Cp p ≃ Fin (p ^ (m + 1)) :=
  (Equiv.prodComm _ _).trans ((Multiplicative.toAdd.prodCongr (Equiv.refl _)).trans (pt p m))

/-- The wreath product of `W_m` by `ℤ/p` as a group of permutations of `p ^ (m + 1)` points. -/
def toPerm (m : ℕ) : W p m ≀ᵣ Cp p →* Perm (Fin (p ^ (m + 1))) :=
  (pairs m).permCongrHom.toMonoidHom.comp (RegularWreathProduct.toPerm (W p m) (Cp p) (Fin (p ^ m)))

lemma toPerm_apply (m : ℕ) (w : W p m ≀ᵣ Cp p) (t : ZMod p) (y : Fin (p ^ m)) :
    toPerm m w (pt p m (t, y)) = pt p m (t + Multiplicative.toAdd w.right,
      (w.left (Multiplicative.ofAdd (t + Multiplicative.toAdd w.right)) : Perm (Fin (p ^ m))) y) := by
  have e : pt p m (t, y) = pairs m (y, Multiplicative.ofAdd t) := rfl
  rw [e]
  change pairs m (w • ((pairs m).symm (pairs m (y, Multiplicative.ofAdd t)))) = _
  rw [Equiv.symm_apply_apply, RegularWreathProduct.smul_def, mul_comm]
  rfl

lemma toPerm_injective (m : ℕ) : Function.Injective (toPerm (p := p) m) := by
  have : Nonempty (Fin (p ^ m)) := ⟨⟨0, pow_pos hp.out.pos m⟩⟩
  exact ((pairs m).permCongrHom.injective).comp
    (RegularWreathProduct.toPermInj (W p m) (Cp p) (Fin (p ^ m)))

lemma toPerm_range (m : ℕ) : (toPerm (p := p) m).range = W p (m + 1) := by
  ext g
  rw [mem_iff_blocks, MonoidHom.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, _, toPerm_apply m w⟩
  · rintro ⟨u, h, hb⟩
    refine ⟨⟨fun s => h (Multiplicative.toAdd s - u), Multiplicative.ofAdd u⟩, ?_⟩
    refine Equiv.ext fun x => ?_
    obtain ⟨⟨t, y⟩, rfl⟩ := (pt p m).surjective x
    rw [toPerm_apply, hb]
    simp

/-- `W_{m+1}` is the wreath product of `W_m` by `ℤ/p`, with the action on blocks. -/
noncomputable def wreath (m : ℕ) : W p m ≀ᵣ Cp p ≃* W p (m + 1) :=
  (MonoidHom.ofInjective (toPerm_injective m)).trans (MulEquiv.subgroupCongr (toPerm_range m))

lemma wreath_apply (m : ℕ) (w : W p m ≀ᵣ Cp p) :
    (wreath m w : Perm (Fin (p ^ (m + 1)))) = toPerm m w := rfl

/-- `|W_{m+1}| = p |W_m| ^ p`. -/
theorem card_succ (m : ℕ) : Nat.card (W p (m + 1)) = p * Nat.card (W p m) ^ p := by
  rw [← Nat.card_congr (wreath m).toEquiv, RegularWreathProduct.card, mul_comm]
  have : Nat.card (Cp p) = p := Nat.card_zmod p
  rw [this]

omit hp in
lemma subsingleton_zero : Subsingleton (Perm (Fin (p ^ 0))) := by
  rw [pow_zero]; infer_instance

lemma card_zero : Nat.card (W p 0) = 1 := by
  have := subsingleton_zero (p := p)
  exact Nat.card_unique

/-- `W_k` is the `k`-fold iterated wreath product of cyclic groups of order `p`. -/
theorem iterated (k : ℕ) : Nonempty (W p k ≃* IteratedWreathProduct (Cp p) k) := by
  induction k with
  | zero =>
    have := subsingleton_zero (p := p)
    have : Unique (IteratedWreathProduct (Cp p) 0) := inferInstanceAs (Unique PUnit)
    have : Unique (W p 0) := ⟨⟨1⟩, fun a => Subsingleton.elim a 1⟩
    exact ⟨MulEquiv.ofUnique⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(wreath m).symm.trans (RegularWreathProduct.congr e (MulEquiv.refl (Cp p)))⟩

/-! ### Generators -/

/-- `x ↦ x + p ^ m` modulo `p ^ (m + 1)`, which moves the blocks round. -/
def shift (m : ℕ) : Perm (Fin (p ^ (m + 1))) :=
  (pt p m).permCongr ((Equiv.addRight 1).prodCongr (Equiv.refl _))

lemma shift_pt (m : ℕ) (t : ZMod p) (y : Fin (p ^ m)) :
    shift m (pt p m (t, y)) = pt p m (t + 1, y) := by
  rw [shift, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem shift_val (m : ℕ) (x : Fin (p ^ (m + 1))) :
    (shift m x : ℕ) = (x + p ^ m) % p ^ (m + 1) := by
  obtain ⟨⟨t, y⟩, rfl⟩ := (pt p m).surjective x
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  rw [shift_pt, pt_val, pt_val, ZMod.val_add, ZMod.val_one]
  have hy := y.2
  have e : t.val * p ^ m + y + p ^ m = y + p ^ m * (t.val + 1) := by ring
  rw [e, pow_succ, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy,
    Nat.add_mul_div_left _ _ (pow_pos hp.out.pos m), Nat.div_eq_of_lt hy, zero_add]
  ring

/-- `g` acts as an element of `W_m` on block `0` and fixes the other blocks. -/
def OnBlockZero (m : ℕ) (g : Perm (Fin (p ^ (m + 1)))) : Prop :=
  ∃ h ∈ W p m, (∀ y, g (pt p m (0, y)) = pt p m (0, h y)) ∧
    ∀ t y, t ≠ 0 → g (pt p m (t, y)) = pt p m (t, y)

/-- The elements of the base group. -/
def base (m : ℕ) : (Cp p → W p m) →* W p m ≀ᵣ Cp p where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

theorem generators (m : ℕ) :
    W p (m + 1) = closure ({shift m} ∪ {g | OnBlockZero m g}) := by
  set K := closure ({shift m} ∪ {g | OnBlockZero (p := p) m g}) with hK
  have hs : toPerm m (RegularWreathProduct.inl (Multiplicative.ofAdd 1)) = shift (p := p) m := by
    refine Equiv.ext fun x => ?_
    obtain ⟨⟨t, y⟩, rfl⟩ := (pt p m).surjective x
    rw [toPerm_apply, shift_pt]
    simp
  have hz (h : W p m) (t y) : toPerm m (base m (Pi.mulSingle 1 h)) (pt p m (t, y)) =
      pt p m (t, ((Pi.mulSingle 1 h : Cp p → W p m) (Multiplicative.ofAdd t) :
        Perm (Fin (p ^ m))) y) := by
    rw [toPerm_apply]
    simp [base]
  apply le_antisymm
  · rw [← toPerm_range, MonoidHom.range_eq_map, map_le_iff_le_comap]
    -- the powers of the shift
    have c1 (q : Cp p) : RegularWreathProduct.inl q ∈ K.comap (toPerm m) := by
      have h1 : RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ZMod p)) ∈
          K.comap (toPerm (p := p) m) := by
        rw [mem_comap, hs]
        exact subset_closure (Or.inl rfl)
      have h2 : q = Multiplicative.ofAdd (1 : ZMod p) ^ (Multiplicative.toAdd q).val := by
        rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl
      rw [h2, map_pow]
      exact pow_mem h1 _
    -- a copy of `W_m` on each block, by conjugation with powers of the shift
    have c2 (q : Cp p) (h : W p m) : base m (Pi.mulSingle q h) ∈ K.comap (toPerm m) := by
      have h1 : base m (Pi.mulSingle 1 h) ∈ K.comap (toPerm m) := by
        rw [mem_comap]
        refine subset_closure (Or.inr ⟨h, h.2, fun y => ?_, fun t y ht => ?_⟩)
        · rw [hz, show Multiplicative.ofAdd (0 : ZMod p) = 1 from rfl, Pi.mulSingle_eq_same]
        · rw [hz, Pi.mulSingle_eq_of_ne (show Multiplicative.ofAdd t ≠ 1 from ht)]
          rfl
      have h2 : base m (Pi.mulSingle q h) = RegularWreathProduct.inl q *
          base m (Pi.mulSingle 1 h) * (RegularWreathProduct.inl q)⁻¹ := by
        refine RegularWreathProduct.ext (funext fun s => ?_) (by simp [base])
        by_cases hsq : s = q
        · subst hsq; simp [base]
        · have : q⁻¹ * s ≠ 1 := fun h => hsq (inv_mul_eq_one.mp h).symm
          simp [base, Pi.mulSingle_eq_of_ne hsq, Pi.mulSingle_eq_of_ne this]
      rw [h2]
      exact mul_mem (mul_mem (c1 q) h1) (inv_mem (c1 q))
    rintro w -
    have hw : w = base m w.left * RegularWreathProduct.inl w.right := by
      ext <;> simp [base]
    rw [hw]
    refine mul_mem ?_ (c1 _)
    exact Subgroup.pi_mem_of_mulSingle_mem (H := (K.comap (toPerm m)).comap (base m)) w.left
      fun q => c2 q _
  · rw [hK, closure_le]
    rintro g (rfl | ⟨h, hh, h0, h1⟩)
    · rw [← hs, ← toPerm_range]
      exact ⟨_, rfl⟩
    · refine (mem_iff_blocks g).mpr
        ⟨0, fun t => if t = 0 then ⟨h, hh⟩ else 1, fun t y => ?_⟩
      by_cases ht : t = 0
      · subst ht; simp [h0]
      · simp [ht, h1 t y ht]

/-! ### `k = 1` -/

lemma card_one : Nat.card (W p 1) = p := by
  rw [show 1 = 0 + 1 from rfl, card_succ, card_zero, one_pow, mul_one]

lemma shift_order : orderOf (shift (p := p) 0) = p := by
  have hm : shift (p := p) 0 ∈ W p (0 + 1) := by
    rw [generators]; exact subset_closure (Or.inl rfl)
  have hd := (W p (0 + 1)).orderOf_dvd_natCard hm
  rw [show Nat.card (W p (0 + 1)) = p from card_one] at hd
  refine ((Nat.dvd_prime hp.out).mp hd).resolve_left fun h => ?_
  have h1 := orderOf_eq_one_iff.mp h
  have h2 := shift_pt (p := p) 0 0 ⟨0, by simp⟩
  rw [h1, Perm.one_apply] at h2
  have h3 := congrArg Prod.fst ((pt p 0).injective h2)
  simp at h3

/-- `W_1` is generated by `x ↦ x + 1`. -/
theorem one_eq : W p 1 = zpowers (shift 0) := by
  have hm : shift (p := p) 0 ∈ W p (0 + 1) := by
    rw [generators]; exact subset_closure (Or.inl rfl)
  refine (eq_of_le_of_card_ge ((zpowers_le).mpr hm) ?_).symm
  rw [Nat.card_zpowers, shift_order]
  exact card_one.le

/-- `x ↦ x + 1` is one cycle through all `p` points. -/
theorem shift_isCycle : (shift (p := p) 0).IsCycle ∧ ∀ x, shift (p := p) 0 x ≠ x := by
  refine ⟨Perm.isCycle_of_prime_order' ((shift_order (p := p)).symm ▸ hp.out) ?_, fun x hx => ?_⟩
  · rw [shift_order, Fintype.card_fin]
    have := hp.out.pos
    simp; omega
  · obtain ⟨⟨t, y⟩, rfl⟩ := (pt p 0).surjective x
    rw [shift_pt] at hx
    have := congrArg Prod.fst ((pt p 0).injective hx)
    simp at this

end Arche.Lessons.Catalogue.Sylow.SharedS09Triangular
