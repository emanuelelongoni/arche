import Mathlib
import Arche.Lessons.Astra.NilpotentNormaliserCondition1.Chains

/-! Helpers for `B30`: subnormal chains, class from commutators, dihedral groups. -/

namespace Arche.Lessons.Sol.L6.B30

open Subgroup Group
open scoped commutatorElement

/-! ### Subnormal chains -/

section Chains
variable {G : Type*} [Group G]

/-- `H = H_d ⊴ ⋯ ⊴ H_0 = G`. -/
def IsChain (H : Subgroup G) (d : ℕ) : Prop :=
  ∃ f : ℕ → Subgroup G, f 0 = ⊤ ∧ f d = H ∧
    ∀ i < d, f (i + 1) ≤ f i ∧ f i ≤ normalizer (f (i + 1) : Set G)

def HasDefect (H : Subgroup G) (d : ℕ) : Prop := IsChain H d ∧ ∀ e, IsChain H e → d ≤ e

def tower (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | j + 1 => normalizer (tower H j : Set G)

def Steps (H : Subgroup G) (s : ℕ) : Prop := tower H s = ⊤ ∧ ∀ t, tower H t = ⊤ → s ≤ t

def ncl (H K : Subgroup G) : Subgroup G := closure {x | ∃ g ∈ K, ∃ h ∈ H, x = g * h * g⁻¹}

lemma le_ncl (H K : Subgroup G) : H ≤ ncl H K := fun h hh =>
  subset_closure ⟨1, K.one_mem, h, hh, by group⟩

lemma ncl_le_of_normal {H K L : Subgroup G} (hHL : H ≤ L) (hn : K ≤ normalizer (L : Set G)) :
    ncl H K ≤ L := by
  refine (closure_le _).2 ?_
  rintro _ ⟨g, hg, h, hh, rfl⟩
  exact (Subgroup.mem_normalizer_iff.1 (hn hg) h).1 (hHL hh)

lemma chain_le {H : Subgroup G} {d : ℕ} {f : ℕ → Subgroup G} (hd : f d = H)
    (h : ∀ i < d, f (i + 1) ≤ f i ∧ f i ≤ normalizer (f (i + 1) : Set G)) :
    ∀ j i, i + j = d → H ≤ f i := by
  intro j
  induction j with
  | zero => intro i hi; simp at hi; subst hi; exact hd.ge
  | succ j ih =>
    intro i hi
    exact (ih (i + 1) (by omega)).trans (h i (by omega)).1

lemma closure_series_le {H : Subgroup G} {d : ℕ} {f : ℕ → Subgroup G} (h0 : f 0 = ⊤) (hd : f d = H)
    (h : ∀ i < d, f (i + 1) ≤ f i ∧ f i ≤ normalizer (f (i + 1) : Set G))
    (N : ℕ → Subgroup G) (N0 : N 0 = ⊤) (m : ℕ) (hN : ∀ i < m, ncl H (N i) = N (i + 1)) :
    ∀ i, i ≤ d → i ≤ m → N i ≤ f i := by
  intro i
  induction i with
  | zero => intros; rw [h0]; exact le_top
  | succ i ih =>
    intro hid him
    rw [← hN i (by omega)]
    refine (show ncl H (N i) ≤ ncl H (f i) from closure_mono ?_).trans
      (ncl_le_of_normal (chain_le hd h (d - (i + 1)) (i + 1) (by omega)) (h i (by omega)).2)
    rintro _ ⟨g, hg, x, hx, rfl⟩
    exact ⟨g, ih (by omega) (by omega) hg, x, hx, rfl⟩

lemma chain_of_tower (H : Subgroup G) (j : ℕ) (h : tower H j = ⊤) : IsChain H j := by
  refine ⟨fun i => tower H (j - i), by simpa using h, by simp [tower], fun i hi => ?_⟩
  have e : j - i = (j - (i + 1)) + 1 := by omega
  simp only [e, tower]
  exact ⟨le_normalizer, le_rfl⟩

lemma chain_zero (H : Subgroup G) : IsChain H 0 ↔ H = ⊤ := by
  constructor
  · rintro ⟨f, h0, hd, -⟩; rw [← hd, h0]
  · intro h; exact ⟨fun _ => ⊤, rfl, h.symm, fun i hi => absurd hi (by omega)⟩

lemma chain_one (H : Subgroup G) : IsChain H 1 ↔ H.Normal := by
  constructor
  · rintro ⟨f, h0, hd, h⟩
    have := (h 0 (by omega)).2
    rw [h0, hd] at this
    exact normalizer_eq_top_iff.1 (top_le_iff.1 this)
  · intro hn
    refine ⟨fun i => if i = 0 then ⊤ else H, rfl, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp [normalizer_eq_top_iff.2 hn]

lemma chain_two (H : Subgroup G) :
    IsChain H 2 ↔ ∀ g : G, ∀ h ∈ H, g * h * g⁻¹ ∈ normalizer (H : Set G) := by
  constructor
  · rintro ⟨f, h0, hd, h⟩ g x hx
    have a := (h 0 (by omega)).2
    have b := (h 1 (by omega))
    have x1 : x ∈ f 1 := b.1 (by rw [hd]; exact hx)
    rw [h0] at a
    have := b.2 ((Subgroup.mem_normalizer_iff.1 (a (mem_top g)) x).1 x1)
    rwa [hd] at this
  · intro hc
    have hN : (ncl H ⊤).Normal := by
      refine ⟨fun n hn g => ?_⟩
      have : ncl H ⊤ ≤ (ncl H ⊤).comap (MulAut.conj g).toMonoidHom := by
        refine (closure_le _).2 ?_
        rintro _ ⟨a, -, x, hx, rfl⟩
        refine subset_closure ⟨g * a, mem_top _, x, hx, ?_⟩
        simp [mul_assoc]
      simpa using this hn
    refine ⟨fun i => if i = 0 then ⊤ else if i = 1 then ncl H ⊤ else H, rfl, rfl, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [normalizer_eq_top_iff.2 hN]
    · simp only [one_ne_zero, if_false, if_true, show (1 : ℕ) + 1 = 2 from rfl,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      refine ⟨le_ncl _ _, (closure_le _).2 ?_⟩
      rintro _ ⟨g, -, x, hx, rfl⟩
      exact hc g x hx

end Chains

/-! ### Class of a group from its commutators -/

section ClassHelpers
variable {G : Type*} [Group G]

lemma class_abelian [Nontrivial G] (hc : ∀ a b : G, a * b = b * a) :
    IsNilpotent G ∧ nilpotencyClass G = 1 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  have : IsNilpotent G := inferInstance
  refine ⟨this, le_antisymm CommGroup.nilpotencyClass_le_one (Nat.one_le_iff_ne_zero.2 fun h => ?_)⟩
  exact not_subsingleton G (nilpotencyClass_zero_iff_subsingleton.1 h)

lemma lcs_one : (⊤ : Subgroup G).lowerCentralSeries 1 = _root_.commutator G := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
    _root_.commutator_def]

lemma lcs_two : (⊤ : Subgroup G).lowerCentralSeries 2 = ⁅_root_.commutator G, (⊤ : Subgroup G)⁆ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, lcs_one]

lemma nil_of_lcs {n : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) : IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨n, h⟩

lemma class_eq_of_lcs {n : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries (n + 1) = ⊥)
    (h' : (⊤ : Subgroup G).lowerCentralSeries n ≠ ⊥) :
    IsNilpotent G ∧ nilpotencyClass G = n + 1 := by
  have := nil_of_lcs h
  refine ⟨this, le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h) ?_⟩
  by_contra hh
  exact h' (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega))

lemma class_two (hc : _root_.commutator G ≤ center G) (hne : _root_.commutator G ≠ ⊥) :
    IsNilpotent G ∧ nilpotencyClass G = 2 := by
  refine class_eq_of_lcs (n := 1) ?_ (by rwa [lcs_one])
  rw [show (1 : ℕ) + 1 = 2 from rfl, lcs_two, commutator_eq_bot_iff_le_centralizer,
    coe_top, centralizer_univ]
  exact hc

/-- Finite groups whose derived subgroup is generated by one commutator `c`. -/
lemma derived_eq (c x y : G) (hxy : ⁅x, y⁆ = c) (n : ℕ)
    (h : ∀ a b : G, ∃ k : Fin n, ⁅a, b⁆ = c ^ (k : ℕ)) : _root_.commutator G = zpowers c := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    obtain ⟨k, hk⟩ := h a b
    rw [hk]; exact pow_mem (mem_zpowers c) _
  · rw [zpowers_le, ← hxy, _root_.commutator_def]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma center_eq (c : G) (hc : ∀ g, g * c = c * g) (n : ℕ)
    (h : ∀ z : G, (∀ g, g * z = z * g) → ∃ k : Fin n, z = c ^ (k : ℕ)) : center G = zpowers c := by
  apply le_antisymm
  · intro z hz
    obtain ⟨k, hk⟩ := h z (mem_center_iff.1 hz)
    rw [hk]; exact pow_mem (mem_zpowers c) _
  · rw [zpowers_le]; exact mem_center_iff.2 hc

lemma card_zp {c : G} {n : ℕ} (hn : 0 < n) (h1 : c ^ n = 1) (h2 : ∀ m : Fin n, c ^ (m : ℕ) = 1 → (m:ℕ) = 0) :
    Nat.card (zpowers c) = n := by
  rw [Nat.card_zpowers, orderOf_eq_iff hn]
  exact ⟨h1, fun m hm h0 h => by have := h2 ⟨m, hm⟩ h; simp at this; omega⟩

lemma two_of (c : G) (hc : c ∈ center G) (h1 : c ≠ 1) (hd : _root_.commutator G = zpowers c) :
    IsNilpotent G ∧ nilpotencyClass G = 2 :=
  class_two (by rw [hd, zpowers_le]; exact hc) (by rw [hd, Ne, zpowers_eq_bot]; exact h1)

lemma three_of (c : G) (n : ℕ) (hd : _root_.commutator G = zpowers c) (hn : c ^ n = 1) (hn0 : 0 < n)
    (hcen : ∀ (k : Fin n) (g h : G), h * ⁅c ^ (k:ℕ), g⁆ = ⁅c ^ (k:ℕ), g⁆ * h)
    (g : G) (hne : ⁅c, g⁆ ≠ 1) : IsNilpotent G ∧ nilpotencyClass G = 3 := by
  refine class_eq_of_lcs (n := 2) ?_ ?_
  · rw [show (2 : ℕ) + 1 = 2 + 1 from rfl, Subgroup.lowerCentralSeries_succ,
      commutator_eq_bot_iff_le_centralizer, coe_top, centralizer_univ, lcs_two, commutator_le]
    intro a ha b _
    rw [hd] at ha
    have hfin : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn0, hn⟩
    obtain ⟨m, rfl⟩ := hfin.mem_powers_iff_mem_zpowers.2 ha
    have := hcen ⟨m % n, Nat.mod_lt _ hn0⟩ b
    simp only at this
    rw [← pow_eq_pow_mod m hn] at this
    exact mem_center_iff.2 this
  · intro h
    rw [lcs_two, hd] at h
    have : ⁅c, g⁆ ∈ ⁅zpowers c, (⊤ : Subgroup G)⁆ :=
      commutator_mem_commutator (mem_zpowers c) (mem_top g)
    rw [h, mem_bot] at this
    exact hne this

end ClassHelpers

/-! ### Normaliser condition 14 -/

namespace Dih
open DihedralGroup
variable (k : ℕ)

def A (m : ℕ) : AddSubgroup (ZMod (2 ^ k)) := AddSubgroup.zmultiples ((2 ^ m : ℕ) : ZMod (2 ^ k))

lemma mem_A {m : ℕ} (hm : m ≤ k) (t : ℕ) : (t : ZMod (2 ^ k)) ∈ A k m ↔ 2 ^ m ∣ t := by
  constructor
  · rintro ⟨z, hz⟩
    have h : ((z * 2 ^ m : ℤ) : ZMod (2 ^ k)) = ((t : ℤ) : ZMod (2 ^ k)) := by
      simpa [zsmul_eq_mul] using hz
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h2 : ((2 ^ m : ℕ) : ℤ) ∣ (t : ℤ) - z * 2 ^ m :=
      (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow 2 hm)).trans h
    have h3 : ((2 ^ m : ℕ) : ℤ) ∣ z * 2 ^ m := ⟨z, by push_cast; ring⟩
    have := dvd_add h2 h3
    rw [sub_add_cancel] at this
    exact Int.natCast_dvd_natCast.1 this
  · rintro ⟨c, rfl⟩
    exact ⟨(c : ℤ), by simp [mul_comm]⟩

def K (m : ℕ) : Subgroup (DihedralGroup (2 ^ k)) where
  carrier := {g | match g with | r i => i ∈ A k m | sr i => i ∈ A k m}
  one_mem' := (A k m).zero_mem
  mul_mem' := by
    rintro (i | i) (j | j) hi hj
    · exact (A k m).add_mem hi hj
    · exact (A k m).sub_mem hj hi
    · exact (A k m).add_mem hi hj
    · exact (A k m).sub_mem hj hi
  inv_mem' := by
    rintro (i | i) hi
    · exact (A k m).neg_mem hi
    · exact hi

@[simp] lemma r_mem (m i) : r i ∈ K k m ↔ i ∈ A k m := Iff.rfl
@[simp] lemma sr_mem (m i) : sr i ∈ K k m ↔ i ∈ A k m := Iff.rfl

lemma gen_mem (m : ℕ) : ((2 ^ m : ℕ) : ZMod (2 ^ k)) ∈ A k m := AddSubgroup.mem_zmultiples _

lemma K_eq (m : ℕ) : K k m = closure {sr 0, r ((2 ^ m : ℕ) : ZMod (2 ^ k))} := by
  apply le_antisymm
  · have hr : ∀ i ∈ A k m, r i ∈ closure {sr 0, r ((2 ^ m : ℕ) : ZMod (2 ^ k))} := by
      intro i ⟨z, hz⟩
      have : r ((2 ^ m : ℕ) : ZMod (2 ^ k)) ^ z = r i := by
        rw [r_zpow, ← hz]; simp [mul_comm]
      rw [← this]
      exact zpow_mem (subset_closure (by simp)) _
    rintro (i | i) hi
    · exact hr i hi
    · have : sr i = sr 0 * r i := by simp
      rw [this]; exact mul_mem (subset_closure (by simp)) (hr i hi)
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact (A k m).zero_mem
    · exact gen_mem k m

lemma card_A {m : ℕ} (hm : m ≤ k) : Nat.card (A k m) = 2 ^ (k - m) := by
  have h2 : 2 ^ m ∣ 2 ^ k := Nat.pow_dvd_pow 2 hm
  rw [A, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by positivity), Nat.gcd_eq_right h2,
    Nat.pow_div hm (by omega)]

lemma card_K {m : ℕ} (hm : m ≤ k) : Nat.card (K k m) = 2 ^ (k - m + 1) := by
  let e : K k m ≃ A k m ⊕ A k m :=
    { toFun := fun g => match g with
        | ⟨r i, h⟩ => .inl ⟨i, h⟩
        | ⟨sr i, h⟩ => .inr ⟨i, h⟩
      invFun := Sum.elim (fun i => ⟨r i.1, i.2⟩) (fun i => ⟨sr i.1, i.2⟩)
      left_inv := by rintro ⟨(i | i), h⟩ <;> rfl
      right_inv := by rintro (⟨i, h⟩ | ⟨i, h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, card_A k hm, pow_succ]
  ring

lemma K_zero : K k 0 = ⊤ := by
  have : ∀ i : ZMod (2 ^ k), i ∈ A k 0 := fun i => by
    have := (mem_A k (Nat.zero_le _) i.val).2 (by simp)
    simpa using this
  rw [eq_top_iff]
  rintro (i | i) - <;> exact this i

lemma A_top : A k k = ⊥ := by
  rw [A, ZMod.natCast_self, AddSubgroup.zmultiples_zero_eq_bot]

lemma sr_sq (i : ZMod (2 ^ k)) : sr i ^ 2 = 1 := by simp [pow_two]

lemma mem_zp_sr (i : ZMod (2 ^ k)) (x : DihedralGroup (2 ^ k)) :
    x ∈ zpowers (sr i) ↔ x = 1 ∨ x = sr i := by
  constructor
  · intro hx
    have hf : IsOfFinOrder (sr i) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, by omega, sr_sq k i⟩
    obtain ⟨m, rfl⟩ := hf.mem_powers_iff_mem_zpowers.2 hx
    change sr i ^ m = 1 ∨ sr i ^ m = sr i
    rw [pow_eq_pow_mod m (sr_sq k i)]
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma K_top : K k k = zpowers (sr 0) := by
  ext (i | i)
  · rw [r_mem, A_top, AddSubgroup.mem_bot, mem_zp_sr]
    constructor
    · rintro rfl; exact .inl r_zero
    · rintro (h | h)
      · exact r.inj h
      · cases h
  · rw [sr_mem, A_top, AddSubgroup.mem_bot, mem_zp_sr]
    constructor
    · rintro rfl; exact .inr rfl
    · rintro (h | h)
      · cases h
      · exact sr.inj h

lemma two_mul_mem {m : ℕ} (hm : m ≤ k) (h1 : 1 ≤ m) (v : ZMod (2 ^ k)) :
    2 * v ∈ A k m ↔ v ∈ A k (m - 1) := by
  have e1 : (2 * v) = ((2 * v.val : ℕ) : ZMod (2 ^ k)) := by simp
  have e2 : v ∈ A k (m - 1) ↔ ((v.val : ℕ) : ZMod (2 ^ k)) ∈ A k (m - 1) := by simp
  rw [e1, e2, mem_A k hm, mem_A k (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by omega)]

lemma normalizer_K {m : ℕ} (hm : m ≤ k) (h1 : 1 ≤ m) :
    normalizer (K k m : Set (DihedralGroup (2 ^ k))) = K k (m - 1) := by
  have mono : A k m ≤ A k (m - 1) := by
    intro x hx
    have : (x.val : ZMod (2 ^ k)) ∈ A k m := by simpa using hx
    rw [mem_A k hm] at this
    have := (mem_A k (show m - 1 ≤ k by omega) x.val).2
      ((Nat.pow_dvd_pow 2 (by omega)).trans this)
    simpa using this
  have key : ∀ g : DihedralGroup (2 ^ k), g ∈ K k (m - 1) →
      ∀ n ∈ K k m, g * n * g⁻¹ ∈ K k m := by
    rintro (v | v) hv (i | i) hn
    · have hv2 := (two_mul_mem k hm h1 v).2 hv
      simpa using hn
    · have hv2 := (two_mul_mem k hm h1 v).2 hv
      simp only [inv_r, r_mul_sr, sr_mul_r, sr_mem]
      have : i - v + -v = i - 2 * v := by ring
      rw [this]; exact (A k m).sub_mem hn hv2
    · have : sr v * r i * (sr v)⁻¹ = r (-i) := by simp
      rw [this]; exact (A k m).neg_mem hn
    · have hv2 := (two_mul_mem k hm h1 v).2 hv
      have : sr v * sr i * (sr v)⁻¹ = sr (2 * v - i) := by simp; ring
      rw [this]; exact (A k m).sub_mem hv2 hn
  apply le_antisymm
  · intro g hg
    have h0 := (Subgroup.mem_normalizer_iff.1 hg (sr 0)).1 (show sr 0 ∈ K k m from (A k m).zero_mem)
    rcases g with v | v
    · have : r v * sr 0 * (r v)⁻¹ = sr (-(2 * v)) := by simp; ring
      rw [this, sr_mem, neg_mem_iff] at h0
      exact (two_mul_mem k hm h1 v).1 h0
    · have : sr v * sr 0 * (sr v)⁻¹ = sr (2 * v) := by simp; ring
      rw [this, sr_mem] at h0
      exact (two_mul_mem k hm h1 v).1 h0
  · intro g hg n
    refine ⟨key g hg n, fun h => ?_⟩
    have := key g⁻¹ (inv_mem hg) _ h
    simpa [mul_assoc] using this

lemma ncl_K {m : ℕ} (hm : m < k) : ncl (zpowers (sr 0)) (K k m) = K k (m + 1) := by
  have hH : zpowers (sr 0) ≤ K k (m + 1) := zpowers_le.2 (A k (m+1)).zero_mem
  have hN : K k m = normalizer (K k (m + 1) : Set (DihedralGroup (2 ^ k))) := by
    rw [normalizer_K k (by omega) (by omega), Nat.add_sub_cancel]
  refine le_antisymm (ncl_le_of_normal hH hN.le) ?_
  rw [K_eq, closure_le]
  have s0 : sr 0 ∈ ncl (zpowers (sr (0 : ZMod (2 ^ k)))) (K k m) := le_ncl _ _ (mem_zpowers _)
  rintro x (rfl | rfl)
  · exact s0
  · set w : ZMod (2 ^ k) := ((2 ^ m : ℕ) : ZMod (2 ^ k)) with hw
    have c : r w * sr 0 * (r w)⁻¹ ∈ ncl (zpowers (sr (0 : ZMod (2 ^ k)))) (K k m) :=
      subset_closure ⟨r w, gen_mem k m, sr 0, mem_zpowers _, rfl⟩
    have e : r w * sr 0 * (r w)⁻¹ * sr 0 = r ((2 ^ (m + 1) : ℕ) : ZMod (2 ^ k)) := by
      have : ((2 ^ (m + 1) : ℕ) : ZMod (2 ^ k)) = 2 * w := by rw [hw, pow_succ']; push_cast; ring
      rw [this]; simp; ring
    rw [← e]
    exact mul_mem c s0

lemma tower_eq (j : ℕ) (hj : j ≤ k) : tower (zpowers (sr (0 : ZMod (2 ^ k)))) j = K k (k - j) := by
  induction j with
  | zero => rw [Nat.sub_zero, K_top]; rfl
  | succ j ih =>
    rw [tower, ih (by omega), normalizer_K k (by omega) (by omega)]
    congr 1

lemma conj_card (hk : 1 ≤ k) :
    Nat.card {C : Subgroup (DihedralGroup (2 ^ k)) //
      ∃ g, C = (zpowers (sr 0)).map (MulAut.conj g).toMonoidHom} = 2 ^ (k - 1) := by
  have img : ∀ g : DihedralGroup (2 ^ k),
      (zpowers (sr 0)).map (MulAut.conj g).toMonoidHom = zpowers (g * sr 0 * g⁻¹) := by
    intro g; rw [MonoidHom.map_zpowers]; rfl
  have c1 : ∀ v : ZMod (2 ^ k), r (-v) * sr 0 * (r (-v))⁻¹ = sr (2 * v) := by
    intro v; simp; ring
  have c2 : ∀ v : ZMod (2 ^ k), sr v * sr 0 * (sr v)⁻¹ = sr (2 * v) := by
    intro v; simp; ring
  have mem : ∀ i : ZMod (2 ^ k), i ∈ A k 1 ↔ ∃ v, i = 2 * v := by
    intro i
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z : ZMod (2 ^ k)), by simp [mul_comm]⟩
    · rintro ⟨v, rfl⟩
      refine (two_mul_mem k hk le_rfl v).2 ?_
      have := (mem_A k (Nat.zero_le _) v.val).2 (by simp)
      simpa using this
  let f : A k 1 → {C : Subgroup (DihedralGroup (2 ^ k)) //
      ∃ g, C = (zpowers (sr 0)).map (MulAut.conj g).toMonoidHom} := fun i =>
    ⟨zpowers (sr i.1), by
      obtain ⟨v, hv⟩ := (mem i.1).1 i.2
      exact ⟨sr v, by rw [img, c2, hv]⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      have h' : zpowers (sr i.1) = zpowers (sr j.1) := congrArg Subtype.val h
      have := mem_zpowers (sr i.1)
      rw [h', mem_zp_sr] at this
      rcases this with e | e
      · cases e
      · exact Subtype.ext (sr.inj e)
    · rintro ⟨C, g, hg⟩
      rcases g with v | v
      · refine ⟨⟨2 * (-v), (mem _).2 ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
        change zpowers (sr (2 * (-v))) = C
        rw [hg, img, ← c1, neg_neg]
      · refine ⟨⟨2 * v, (mem _).2 ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
        change zpowers (sr (2 * v)) = C
        rw [hg, img, c2]
  rw [← Nat.card_congr (Equiv.ofBijective f bij), card_A k hk]

lemma defect (k : ℕ) : HasDefect (zpowers (sr (0 : ZMod (2 ^ k)))) k := by
  refine ⟨chain_of_tower _ k ?_, fun e ⟨f, h0, hd, h⟩ => ?_⟩
  · rw [tower_eq k k le_rfl, Nat.sub_self, K_zero]
  · by_contra hlt
    have le := closure_series_le h0 hd h (K k) (K_zero k) k (fun i hi => ncl_K k hi) e le_rfl (by omega)
    rw [hd] at le
    have c1 := Subgroup.card_le_of_le le
    have c2 : Nat.card (zpowers (sr (0 : ZMod (2 ^ k)))) = 2 := by
      rw [← K_top, card_K k le_rfl, Nat.sub_self]; rfl
    rw [card_K k (by omega), c2] at c1
    have : 2 ^ 2 ≤ 2 ^ (k - e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

end Dih

/-! ### Dihedral groups with `n` not a power of two -/

open DihedralGroup in
def emb (c m n : ℕ) (h : c * m = n) : DihedralGroup m →* DihedralGroup n :=
  let φ : ZMod m →+ ZMod n :=
    ZMod.lift m ⟨(AddMonoidHom.mulLeft (c : ZMod n)).comp (Int.castAddHom (ZMod n)), by
      simp [← Nat.cast_mul, h]⟩
  { toFun := fun g => match g with | r i => r (φ i) | sr i => sr (φ i)
    map_one' := by change r (φ 0) = r 0; rw [map_zero]
    map_mul' := by
      rintro (i | i) (j | j) <;> simp [map_add, map_sub] }

lemma emb_spec (c m n : ℕ) (h : c * m = n) (z : ℤ) :
    emb c m n h (.r (z : ZMod m)) = .r ((c : ZMod n) * (z : ZMod n)) ∧
    emb c m n h (.sr (z : ZMod m)) = .sr ((c : ZMod n) * (z : ZMod n)) := by
  constructor <;> simp [emb]

open DihedralGroup in
lemma emb_inj (c m n : ℕ) (h : c * m = n) (hc : 0 < c) : Function.Injective (emb c m n h) := by
  have key : ∀ z z' : ℤ, (c : ZMod n) * (z : ZMod n) = (c : ZMod n) * (z' : ZMod n) → (z : ZMod m) = z' := by
    intro z z' e
    have e' : ((c * z : ℤ) : ZMod n) = ((c * z' : ℤ) : ZMod n) := by push_cast; exact e
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e'
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [← h, Nat.cast_mul, ← mul_sub] at e'
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hc.ne')).1 e'
  rintro (i | i) (j | j) e <;> obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i <;>
    obtain ⟨z', rfl⟩ := ZMod.intCast_surjective j
  all_goals simp only [(emb_spec c m n h _).1, (emb_spec c m n h _).2] at e
  · rw [key z z' (r.inj e)]
  · exact absurd e (by simp)
  · exact absurd e (by simp)
  · rw [key z z' (sr.inj e)]

open DihedralGroup in
lemma emb_range (c m n : ℕ) (h : c * m = n) :
    (emb c m n h).range = closure {r (c : ZMod n), sr 0} := by
  apply le_antisymm
  · have hr : ∀ z : ℤ, r ((c : ZMod n) * (z : ZMod n)) ∈ closure {r (c : ZMod n), sr 0} := by
      intro z
      rw [← r_zpow]
      exact zpow_mem (subset_closure (by simp)) _
    rintro _ ⟨(i | i), rfl⟩ <;> obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    · rw [(emb_spec c m n h z).1]; exact hr z
    · rw [(emb_spec c m n h z).2]
      have : sr ((c : ZMod n) * (z : ZMod n)) = sr 0 * r ((c : ZMod n) * (z : ZMod n)) := by simp
      rw [this]; exact mul_mem (subset_closure (by simp)) (hr z)
  · rw [closure_le]
    rintro x (rfl | rfl)
    · refine ⟨.r ((1 : ℤ) : ZMod m), ?_⟩
      rw [(emb_spec c m n h 1).1]; simp
    · refine ⟨.sr ((0 : ℤ) : ZMod m), ?_⟩
      rw [(emb_spec c m n h 0).2]; simp

end Arche.Lessons.Sol.L6.B30
