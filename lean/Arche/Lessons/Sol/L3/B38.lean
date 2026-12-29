import Mathlib
import Arche.Lessons.Astra.PermutationsConjugacy1.Powers

/-!
Certificates for worked solutions on permutations: conjugacy exercises 19 to 22 and
cycle notation exercises 1 to 4.  Points are numbered from `0`, so the point `i` of the
text is `i - 1` here.
-/

namespace Arche.Lessons.Sol.L3.B38

open Equiv Equiv.Perm Subgroup
open scoped Pointwise

/-- x.grp.permutations.conjugacy.19.solution -/
theorem conjugacy19 (n : ℕ) (σ τ : Perm (Fin n)) :
    ((∃ g : Perm (Fin n), (zpowers σ).map (MulAut.conj g).toMonoidHom = zpowers τ) ↔
      σ.cycleType = τ.cycleType) ∧
    (zpowers σ = zpowers τ → σ.cycleType = τ.cycleType) := by
  have key : ∀ σ τ : Perm (Fin n),
      (∃ g : Perm (Fin n), (zpowers σ).map (MulAut.conj g).toMonoidHom = zpowers τ) ↔
      σ.cycleType = τ.cycleType := by
    intro σ τ
    have hmap : ∀ g : Perm (Fin n),
        (zpowers σ).map (MulAut.conj g).toMonoidHom = zpowers (g * σ * g⁻¹) := by
      intro g
      rw [MonoidHom.map_zpowers]
      rfl
    constructor
    · rintro ⟨g, hg⟩
      rw [hmap] at hg
      have h1 : g * σ * g⁻¹ ∈ zpowers τ := hg ▸ mem_zpowers _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h1
      have hord : orderOf (τ ^ k) = orderOf τ := by
        rw [hk, ← Nat.card_zpowers, hg, Nat.card_zpowers]
      have hcop : k.gcd (orderOf τ) = 1 := by
        have h2 : τ ∈ zpowers (τ ^ k) := by
          rw [hk, hg]; exact mem_zpowers _
        obtain ⟨m, hm⟩ := mem_zpowers_iff.1 h2
        rw [← zpow_mul] at hm
        have h3 : τ ^ (k * m - 1) = 1 := by
          rw [zpow_sub, hm, zpow_one, mul_inv_cancel]
        have h4 : (orderOf τ : ℤ) ∣ k * m - 1 := orderOf_dvd_iff_zpow_eq_one.2 h3
        obtain ⟨c, hc⟩ := h4
        have : IsCoprime k (orderOf τ : ℤ) := ⟨m, -c, by linear_combination hc⟩
        exact Int.isCoprime_iff_gcd_eq_one.1 this
      have := ((Arche.Lessons.Astra.PermutationsConjugacy1.Powers.certificate τ).1 k hcop).1
      rw [hk, cycleType_conj] at this
      exact this
    · intro h
      obtain ⟨g, hg⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 h)
      exact ⟨g, by rw [hmap, hg]⟩
  refine ⟨key σ τ, fun h => (key σ τ).1 ⟨1, ?_⟩⟩
  rw [← h]
  have : (MulAut.conj (1 : Perm (Fin n))).toMonoidHom = MonoidHom.id _ := by
    ext; simp
  rw [this, map_id]

/-! ### Exercise 20 -/

/-- The cycle `(0 1 … k-1)` in `Perm (Fin n)`. -/
def cyc (n k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ n) : Perm (Fin n) :=
  Fin.cycleRange ⟨k - 1, by omega⟩

lemma cyc_val {n k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) (x : Fin n) (hx : x.val < k) :
    (cyc n k h1 hk x).val = (x.val + 1) % k := by
  have : NeZero n := ⟨by omega⟩
  unfold cyc
  by_cases h : x.val = k - 1
  · have hx' : x = ⟨k - 1, by omega⟩ := Fin.ext h
    rw [Fin.cycleRange_of_eq hx']
    have : x.val + 1 = k := by omega
    simp [this]
  · have hlt : x < (⟨k - 1, by omega⟩ : Fin n) := by
      rw [Fin.lt_def]; simp only; omega
    rw [Fin.cycleRange_of_lt hlt, Fin.val_add_one_of_lt', Nat.mod_eq_of_lt (by omega)]
    omega

lemma cyc_gt {n k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) (x : Fin n) (hx : k ≤ x.val) :
    cyc n k h1 hk x = x := by
  have : NeZero n := ⟨by omega⟩
  unfold cyc
  apply Fin.cycleRange_of_gt
  rw [Fin.lt_def]; simp only; omega

lemma cyc_type {n k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) :
    (cyc n k (by omega) hk).cycleType = {k} := by
  have : NeZero n := ⟨by omega⟩
  unfold cyc
  rw [Fin.cycleType_cycleRange]
  · simp only; congr 1; omega
  · intro h
    have := congrArg Fin.val h
    simp at this
    omega

lemma cyc_order {n k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) :
    orderOf (cyc n k (by omega) hk) = k := by
  rw [← lcm_cycleType, cyc_type h2 hk]; simp

lemma mem_norm_iff {G : Type*} [Group G] [Finite G] (c g : G) :
    g ∈ normalizer (zpowers c : Set G) ↔ g * c * g⁻¹ ∈ zpowers c := by
  constructor
  · intro h
    exact (mem_normalizer_iff.1 h c).1 (mem_zpowers c)
  · intro h
    have hle : (zpowers c).map (MulAut.conj g).toMonoidHom ≤ zpowers c := by
      rw [MonoidHom.map_zpowers, zpowers_le]; exact h
    have heq : (zpowers c).map (MulAut.conj g).toMonoidHom = zpowers c := by
      apply eq_of_le_of_card_ge hle
      rw [card_map_of_injective (MulAut.conj g).injective]
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      exact hle ⟨x, hx, rfl⟩
    · intro hx
      have hx' : g * x * g⁻¹ ∈ zpowers c := hx
      rw [← heq] at hx'
      obtain ⟨y, hy, e⟩ := hx'
      have : y = x := (MulAut.conj g).injective e
      exact this ▸ hy

/-- The exponents: residues in `[0,k)` coprime to `k`. -/
abbrev units (k : ℕ) : Finset ℕ := (Finset.range k).filter k.Coprime

lemma norm_iff_exp {n k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) (g : Perm (Fin n)) :
    g ∈ normalizer (zpowers (cyc n k (by omega) hk) : Set (Perm (Fin n))) ↔
      ∃ a ∈ units k, g * cyc n k (by omega) hk * g⁻¹ = cyc n k (by omega) hk ^ a := by
  set c := cyc n k (by omega) hk with hc
  have hord : orderOf c = k := cyc_order h2 hk
  rw [mem_norm_iff]
  constructor
  · intro h
    rw [← mem_powers_iff_mem_zpowers] at h
    classical
    obtain ⟨a, ha⟩ := h
    have ha' : g * c * g⁻¹ = c ^ (a % k) := by
      rw [← hord, pow_mod_orderOf]; exact ha.symm
    refine ⟨a % k, ?_, ha'⟩
    have hor : orderOf (c ^ (a % k)) = k := by
      rw [← ha']
      have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c
      simpa [hord] using this
    rw [units, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have h0 : a % k ≠ 0 := by
      intro h0
      rw [h0, pow_zero, orderOf_one] at hor
      omega
    rw [orderOf_pow' c h0, hord] at hor
    rcases Nat.div_eq_self.1 hor with h | h
    · omega
    · exact h
  · rintro ⟨a, _, ha⟩
    rw [ha]; exact npow_mem_zpowers c a

lemma fiber_card {n k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) (a : ℕ) (ha : k.Coprime a) :
    Nat.card {g : Perm (Fin n) //
      g * cyc n k (by omega) hk * g⁻¹ = cyc n k (by omega) hk ^ a} = k * (n - k).factorial := by
  set c := cyc n k (by omega) hk with hc
  have hty : c.cycleType = {k} := cyc_type h2 hk
  have hcent : Nat.card (centralizer ({c} : Set (Perm (Fin n)))) = k * (n - k).factorial := by
    rw [nat_card_centralizer, hty]
    simp [mul_comm]
  have hcop : (a : ℤ).gcd (orderOf c) = 1 := by
    rw [cyc_order h2 hk, Int.gcd_natCast_natCast]; exact Nat.coprime_comm.1 ha
  have := ((Arche.Lessons.Astra.PermutationsConjugacy1.Powers.certificate c).1 a hcop).2
  rw [zpow_natCast] at this
  obtain ⟨g0, hg0⟩ := isConj_iff.1 this.symm
  rw [← hcent]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft g0⁻¹) ?_)
  intro g
  rw [mem_centralizer_singleton_iff]
  simp only [Equiv.coe_mulLeft]
  rw [← hg0]
  constructor
  · intro h
    have h' : g * c = g0 * c * g0⁻¹ * g := by
      rw [← h]; group
    show g0⁻¹ * g * c = c * (g0⁻¹ * g)
    rw [mul_assoc, h']; group
  · intro h
    have h' : g0⁻¹ * g * c = c * (g0⁻¹ * g) := h
    have : g * c = g0 * c * g0⁻¹ * g := by
      calc g * c = g0 * (g0⁻¹ * g * c) := by group
        _ = _ := by rw [h']; group
    rw [this]; group

lemma norm_card {n k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) :
    Nat.card (normalizer (zpowers (cyc n k (by omega) hk) : Set (Perm (Fin n)))) =
      k.totient * k * (n - k).factorial := by
  classical
  set c := cyc n k (by omega) hk with hc
  have hset : Finset.univ.filter (fun g => g ∈ normalizer (zpowers c : Set (Perm (Fin n)))) =
      (units k).biUnion (fun a => Finset.univ.filter (fun g => g * c * g⁻¹ = c ^ a)) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    simpa only [units, Finset.mem_filter] using norm_iff_exp h2 hk g
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m := k * (n - k).factorial)]
    · rw [Nat.totient_eq_card_coprime, mul_assoc]
    · intro a ha
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact fiber_card h2 hk a (Finset.mem_filter.1 ha).2
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_filter]
    intro g _ e1 e2
    apply hab
    have e : c ^ a = c ^ b := e1.symm.trans e2
    have ha' := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    have hb' := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
    have hord : orderOf c = k := cyc_order h2 hk
    exact pow_injOn_Iio_orderOf (by simpa [hord] using ha') (by simpa [hord] using hb') e

lemma pow_val {n k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) (a : ℕ) (x : Fin n) (hx : x.val < k) :
    ((cyc n k h1 hk ^ a) x).val = (x.val + a) % k := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt hx]
  | succ a ih =>
    rw [pow_succ', Perm.mul_apply, cyc_val h1 hk _ (by rw [ih]; exact Nat.mod_lt _ (by omega)), ih,
      Nat.mod_add_mod, add_assoc]

lemma norm_affine {n k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ n) (g : Perm (Fin n)) :
    g ∈ normalizer (zpowers (cyc n k (by omega) hk) : Set (Perm (Fin n))) ↔
      ∃ a b : ℕ, k.Coprime a ∧ ∀ x : Fin n, x.val < k →
        (g x).val < k ∧ (g x).val = (a * x.val + b) % k := by
  have h1 : 1 ≤ k := by omega
  set c := cyc n k h1 hk with hc
  have hmoved : ∀ x : Fin n, x.val < k → c x ≠ x := by
    intro x hx e
    have e' := congrArg Fin.val e
    rw [hc, cyc_val h1 hk x hx] at e'
    rcases Nat.lt_or_ge (x.val + 1) k with h | h
    · rw [Nat.mod_eq_of_lt h] at e'; omega
    · have h' : x.val + 1 = k := by omega
      rw [h', Nat.mod_self] at e'; omega
  rw [norm_iff_exp h2 hk g]
  constructor
  · rintro ⟨a, ha, he⟩
    have hcop := (Finset.mem_filter.1 ha).2
    have hgc : ∀ x, g (c x) = (c ^ a) (g x) := by
      intro x
      rw [← he]; simp [← hc]
    have hin : ∀ x : Fin n, x.val < k → (g x).val < k := by
      intro x hx
      by_contra hcon
      have hfix : c (g x) = g x := cyc_gt h1 hk _ (by omega)
      have : (c ^ a) (g x) = g x := pow_apply_eq_self_of_apply_eq_self hfix a
      rw [← hgc x] at this
      exact hmoved x hx (g.injective this)
    have h0 : (⟨0, by omega⟩ : Fin n).val < k := by simp; omega
    refine ⟨a, (g ⟨0, by omega⟩).val, hcop, fun x hx => ⟨hin x hx, ?_⟩⟩
    have key : ∀ i (hi : i < k), (g ⟨i, by omega⟩).val =
        (a * i + (g ⟨0, by omega⟩).val) % k := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [mul_zero, zero_add, Nat.mod_eq_of_lt (hin _ h0)]
      | succ i ih =>
        intro hi
        have hi' : i < k := by omega
        have hs : c ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
          apply Fin.ext
          rw [hc, cyc_val h1 hk _ hi']
          exact Nat.mod_eq_of_lt hi
        rw [← hs, hgc, pow_val h1 hk a _ (hin _ hi'), ih hi', Nat.mod_add_mod]
        congr 1; ring
    exact key x.val hx
  · rintro ⟨a, b, hcop, h⟩
    refine ⟨a % k, ?_, ?_⟩
    · rw [units, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hcop
    · have hord : orderOf c = k := cyc_order h2 hk
      have hmod : c ^ (a % k) = c ^ a := by
        have := pow_mod_orderOf c a
        rwa [hord] at this
      rw [hmod, mul_inv_eq_iff_eq_mul]
      ext x
      rw [Perm.mul_apply, Perm.mul_apply]
      by_cases hx : x.val < k
      · have hcx : (c x).val < k := by
          rw [hc, cyc_val h1 hk x hx]; exact Nat.mod_lt _ (by omega)
        rw [(h _ hcx).2, pow_val h1 hk a _ (h x hx).1, (h x hx).2, hc, cyc_val h1 hk x hx,
          Nat.mod_add_mod]
        conv_lhs => rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]
        congr 1; ring
      · have hfix : c x = x := cyc_gt h1 hk x (by omega)
        have hgx : k ≤ (g x).val := by
          by_contra hcon
          -- `g` maps the first `k` points onto themselves
          have himg : (Finset.univ.filter fun y : Fin n => y.val < k).image g =
              Finset.univ.filter fun y : Fin n => y.val < k := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact (h z hz).1
            · rw [Finset.card_image_of_injective _ g.injective]
          have : g x ∈ Finset.univ.filter fun y : Fin n => y.val < k := by
            simp; omega
          rw [← himg] at this
          obtain ⟨z, hz, e⟩ := Finset.mem_image.1 this
          rw [g.injective e] at hz
          simp at hz
          exact hx hz
        rw [hfix, pow_apply_eq_self_of_apply_eq_self (cyc_gt h1 hk _ hgx) a]

/-- The conjugates of a subgroup of a finite group are counted by the index of the normaliser. -/
lemma card_conjugates {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Nat.card {K : Subgroup G | ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom} =
      (normalizer (H : Set G)).index := by
  have horb : {K : Subgroup G | ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom} =
      MulAction.orbit (ConjAct G) H := by
    ext K
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨ConjAct.toConjAct g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨ConjAct.ofConjAct g, rfl⟩
  have hstab : (MulAction.stabilizer (ConjAct G) H).index = (normalizer (H : Set G)).index := by
    have : MulAction.stabilizer (ConjAct G) H = (normalizer (H : Set G)).comap
        (ConjAct.ofConjAct : ConjAct G ≃* G).toMonoidHom := by
      ext g
      exact conjAct_pointwise_smul_iff (g := ConjAct.ofConjAct g) (H := H)
    rw [this]
    exact index_comap_of_surjective _ ConjAct.ofConjAct.surjective
  rw [horb, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, hstab]

/-- x.grp.permutations.conjugacy.20.solution -/
theorem conjugacy20 :
    (∀ (n k : ℕ) (h2 : 2 ≤ k) (hk : k ≤ n),
      Nat.card (normalizer (zpowers (cyc n k (by omega) hk) : Set (Perm (Fin n)))) =
          k.totient * k * (n - k).factorial ∧
      ∀ g : Perm (Fin n),
        g ∈ normalizer (zpowers (cyc n k (by omega) hk) : Set (Perm (Fin n))) ↔
          ∃ a b : ℕ, k.Coprime a ∧ ∀ x : Fin n, x.val < k →
            (g x).val < k ∧ (g x).val = (a * x.val + b) % k) ∧
    (∀ (n : ℕ) (h : 1 ≤ n), cyc n 1 le_rfl h = 1 ∧
      Nat.card (normalizer (zpowers (cyc n 1 le_rfl h) : Set (Perm (Fin n)))) = n.factorial) ∧
    (∀ (n : ℕ) (h : 2 ≤ n),
      Nat.card (normalizer (zpowers (cyc n 2 (by omega) h) : Set (Perm (Fin n)))) =
          2 * (n - 2).factorial ∧
      normalizer (zpowers (cyc n 2 (by omega) h) : Set (Perm (Fin n))) =
        centralizer {cyc n 2 (by omega) h}) ∧
    Nat.card (normalizer (zpowers (cyc 4 4 (by omega) le_rfl) : Set (Perm (Fin 4)))) = 8 ∧
    Nat.card (normalizer (zpowers (cyc 5 5 (by omega) le_rfl) : Set (Perm (Fin 5)))) = 20 ∧
    Nat.card {K : Subgroup (Perm (Fin 7)) | ∃ g : Perm (Fin 7),
      K = (zpowers (cyc 7 5 (by omega) (by omega))).map (MulAut.conj g).toMonoidHom} = 126 ∧
    Nat.card (normalizer (zpowers (cyc 7 5 (by omega) (by omega)) : Set (Perm (Fin 7)))) = 40 := by
  have t2 : Nat.totient 2 = 1 := Nat.totient_two
  have t4 : Nat.totient 4 = 2 := by decide
  have t5 : Nat.totient 5 = 4 := Nat.totient_prime Nat.prime_five
  have h40 : Nat.card (normalizer (zpowers (cyc 7 5 (by omega) (by omega)) :
      Set (Perm (Fin 7)))) = 40 := by
    rw [norm_card (by omega) (by omega), t5]; rfl
  refine ⟨fun n k h2 hk => ⟨norm_card h2 hk, norm_affine h2 hk⟩, ?_, ?_, ?_, ?_, ?_, h40⟩
  · intro n h
    have h1 : cyc n 1 le_rfl h = 1 := by
      have : NeZero n := ⟨by omega⟩
      unfold cyc
      exact Fin.cycleRange_zero n
    refine ⟨h1, ?_⟩
    have : normalizer (zpowers (cyc n 1 le_rfl h) : Set (Perm (Fin n))) = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [mem_norm_iff, h1]
      simp
    rw [this, card_top, Nat.card_perm, Nat.card_fin]
  · intro n h
    refine ⟨by rw [norm_card le_rfl h, t2, one_mul], ?_⟩
    ext g
    rw [norm_iff_exp le_rfl h, mem_centralizer_singleton_iff]
    have : units 2 = {1} := by decide
    simp only [this, Finset.mem_singleton, exists_eq_left, pow_one, mul_inv_eq_iff_eq_mul]
    rfl
  · rw [norm_card (by omega) le_rfl, t4]; rfl
  · rw [norm_card (by omega) le_rfl, t5]; rfl
  · rw [card_conjugates]
    have := (normalizer (zpowers (cyc 7 5 (by omega) (by omega)) :
      Set (Perm (Fin 7)))).card_mul_index
    rw [h40, Nat.card_perm, Nat.card_fin, show Nat.factorial 7 = 40 * 126 from rfl] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-! ### Exercise 21 -/

/-- Every permutation is a product of two permutations whose squares are `1`,
the second of which inverts it. -/
lemma invert {X : Type*} (σ : Perm X) :
    ∃ s : Perm X, s * s = 1 ∧ s * σ * s = σ⁻¹ := by
  classical
  let r : X → X := fun x => (Quotient.mk (SameCycle.setoid σ) x).out
  have hr : ∀ x, σ.SameCycle (r x) x := fun x => Quotient.mk_out (s := SameCycle.setoid σ) x
  choose e he using hr
  have hrz : ∀ (x : X) (j : ℤ), r ((σ ^ j) x) = r x := by
    intro x j
    have : Quotient.mk (SameCycle.setoid σ) ((σ ^ j) x) = Quotient.mk (SameCycle.setoid σ) x :=
      Quotient.sound (show σ.SameCycle ((σ ^ j) x) x from
        sameCycle_zpow_left.2 (SameCycle.refl _ _))
    exact congrArg Quotient.out this
  let f : X → X := fun x => (σ ^ (-e x)) (r x)
  -- `f` does not depend on the exponent chosen
  have hf : ∀ (x : X) (m : ℤ), (σ ^ m) (r x) = x → f x = (σ ^ (-m)) (r x) := by
    intro x m hm
    have h : (σ ^ m) (r x) = (σ ^ e x) (r x) := hm.trans (he x).symm
    have := congrArg (σ ^ (-m - e x)) h
    rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add] at this
    rw [show -m - e x + m = -e x by ring, show -m - e x + e x = -m by ring] at this
    exact this
  have hrf : ∀ x, r (f x) = r x := by
    intro x
    have : r (r x) = r x := by
      have h := hrz x (-e x)
      have h2 : (σ ^ (-e x)) x = r x := by
        conv_lhs => arg 2; rw [← he x]
        rw [← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
      rwa [h2] at h
    show r ((σ ^ (-e x)) (r x)) = r x
    rw [hrz, this]
  have hff : ∀ x, f (f x) = x := by
    intro x
    have h1 : (σ ^ (-e x)) (r (f x)) = f x := by rw [hrf]
    rw [hf (f x) (-e x) h1, neg_neg, hrf]
    exact he x
  have hfs : ∀ x, f (σ x) = σ⁻¹ (f x) := by
    intro x
    have hr1 : r (σ x) = r x := by simpa using hrz x 1
    have h1 : (σ ^ (e x + 1)) (r (σ x)) = σ x := by
      rw [hr1, add_comm, zpow_add, zpow_one, Perm.mul_apply, he x]
    rw [hf (σ x) _ h1, hr1]
    show _ = σ⁻¹ ((σ ^ (-e x)) (r x))
    rw [← Perm.mul_apply, show -(e x + 1) = -1 + -e x by ring, zpow_add, zpow_neg_one]
  let s : Perm X := ⟨f, f, hff, hff⟩
  refine ⟨s, Equiv.ext hff, Equiv.ext fun x => ?_⟩
  show f (σ (f x)) = σ⁻¹ x
  rw [hfs, hff]

lemma order_two {G : Type*} [Group G] (x : G) : orderOf x = 2 ↔ x * x = 1 ∧ x ≠ 1 := by
  rw [orderOf_eq_prime_iff, pow_two]

lemma two_involutions (n : ℕ) (hn : 4 ≤ n) (σ : Perm (Fin n)) :
    ∃ s t : Perm (Fin n), orderOf s = 2 ∧ orderOf t = 2 ∧ σ = s * t := by
  simp only [order_two]
  have swap_ne : ∀ a b : Fin n, a ≠ b → swap a b ≠ 1 := by
    intro a b h e
    exact h (swap_eq_one_iff.1 e)
  have two : ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (swap a b * swap c d) * (swap a b * swap c d) = 1 ∧ swap a b * swap c d ≠ 1 ∧
      (swap a b * swap c d) * swap c d = swap a b := by
    intro a b c d hab hac had hbc hbd hcd
    have hdis : Disjoint (swap a b) (swap c d) := by
      intro x
      by_cases h : x = a ∨ x = b
      · right
        rcases h with rfl | rfl
        · exact swap_apply_of_ne_of_ne hac had
        · exact swap_apply_of_ne_of_ne hbc hbd
      · left
        rw [not_or] at h
        exact swap_apply_of_ne_of_ne h.1 h.2
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_two, hdis.commute.mul_pow, pow_two, pow_two, swap_mul_self, swap_mul_self,
        one_mul]
    · intro e
      have := congrArg (fun p : Perm (Fin n) => p a) e
      simp only [Perm.mul_apply, Perm.one_apply] at this
      rw [swap_apply_of_ne_of_ne hac had, swap_apply_left] at this
      exact hab this.symm
    · rw [mul_assoc, swap_mul_self, mul_one]
  by_cases h2 : σ * σ = 1
  · by_cases h1 : σ = 1
    · let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      have hab : a ≠ b := by simp [a, b]
      exact ⟨swap a b, swap a b, ⟨swap_mul_self _ _, swap_ne _ _ hab⟩,
        ⟨swap_mul_self _ _, swap_ne _ _ hab⟩, by rw [h1, swap_mul_self]⟩
    · obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
        by_contra h
        push Not at h
        exact h1 (Equiv.ext h)
      set b := σ a with hb
      have hab : a ≠ b := Ne.symm ha
      have hσb : σ b = a := by
        have := congrArg (fun p : Perm (Fin n) => p a) h2
        simpa [← hb] using this
      have hcomm : σ * swap a b = swap a b * σ := by
        rw [mul_swap_eq_swap_mul, ← hb, hσb, swap_comm]
      have hβ : (swap a b * σ) * (swap a b * σ) = 1 := by
        rw [mul_assoc, ← mul_assoc σ, hcomm, mul_assoc, h2, mul_one, swap_mul_self]
      by_cases h3 : swap a b * σ = 1
      · have hσ : σ = swap a b := by
          have := eq_inv_of_mul_eq_one_right h3
          rwa [swap_inv] at this
        have : 1 < ((Finset.univ.erase a).erase b).card := by
          rw [Finset.card_erase_of_mem (by simp [hab.symm]),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 this
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc hd
        obtain ⟨p1, p2, p3⟩ := two a b c d hab hc.2.symm hd.2.symm hc.1.symm hd.1.symm hcd
        exact ⟨_, swap c d, ⟨p1, p2⟩, ⟨swap_mul_self _ _, swap_ne _ _ hcd⟩,
          by rw [hσ]; exact p3.symm⟩
      · exact ⟨swap a b, swap a b * σ, ⟨swap_mul_self _ _, swap_ne _ _ hab⟩, ⟨hβ, h3⟩,
          by rw [← mul_assoc, swap_mul_self, one_mul]⟩
  · obtain ⟨s, hs, hinv⟩ := invert σ
    have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
    refine ⟨σ * s, s, ⟨?_, ?_⟩, ⟨hs, ?_⟩, by rw [mul_assoc, hs, mul_one]⟩
    · rw [show σ * s * (σ * s) = σ * (s * σ * s) by group, hinv, mul_inv_cancel]
    · intro e
      have hσ : σ = s := by rw [eq_inv_of_mul_eq_one_left e, hsinv]
      exact h2 (by rw [hσ, hs])
    · intro e
      rw [e, one_mul, mul_one] at hinv
      exact h2 (by nth_rw 1 [hinv]; rw [inv_mul_cancel])

/-- x.grp.permutations.conjugacy.21.solution -/
theorem conjugacy21 :
    -- (a) true
    (∀ n : ℕ, 4 ≤ n → ∀ σ : Perm (Fin n),
      ∃ s t : Perm (Fin n), orderOf s = 2 ∧ orderOf t = 2 ∧ σ = s * t) ∧
    -- (b) false
    (¬ ∀ σ : Perm (Fin 3), ∃ s t : Perm (Fin 3), orderOf s = 2 ∧ orderOf t = 2 ∧ σ = s * t) ∧
    (∀ s : Perm (Fin 3), orderOf s = 2 ↔ s.IsSwap) ∧
    (∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      swap a b * swap a c = [a, c, b].formPerm ∧ orderOf (swap a b * swap a c) = 3) ∧
    (∀ a b : Fin 3, a ≠ b →
      ¬ ∃ s t : Perm (Fin 3), orderOf s = 2 ∧ orderOf t = 2 ∧ swap a b = s * t) ∧
    (∀ s : Perm (Fin 2), orderOf s = 2 ↔ s = swap 0 1) ∧
    swap (0 : Fin 2) 1 ^ 2 = 1 ∧
    (¬ ∃ s t : Perm (Fin 2), orderOf s = 2 ∧ orderOf t = 2 ∧ swap 0 1 = s * t) ∧
    -- (c) false
    (∀ (G : Type*) [Group G] (s t : G), orderOf s = 2 → orderOf t = 2 → Commute s t →
      (s * t) ^ 2 = 1 ∧ (orderOf (s * t) = 1 ∨ orderOf (s * t) = 2)) ∧
    (∀ n : ℕ, 4 ≤ n → ¬ ∀ σ : Perm (Fin n),
      ∃ s t : Perm (Fin n), orderOf s = 2 ∧ orderOf t = 2 ∧ Commute s t ∧ σ = s * t) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ σ : Perm (Fin n), σ.cycleType = {3} ∧ orderOf σ = 3 ∧
      ¬ ∃ s t : Perm (Fin n), orderOf s = 2 ∧ orderOf t = 2 ∧ Commute s t ∧ σ = s * t) := by
  have h3 : ¬ ∃ s t : Perm (Fin 3), orderOf s = 2 ∧ orderOf t = 2 ∧ swap 0 1 = s * t := by
    simp only [order_two]; decide
  have comm : ∀ n : ℕ, 3 ≤ n → ∃ σ : Perm (Fin n), σ.cycleType = {3} ∧ orderOf σ = 3 ∧
      ¬ ∃ s t : Perm (Fin n), orderOf s = 2 ∧ orderOf t = 2 ∧ Commute s t ∧ σ = s * t := by
    intro n hn
    refine ⟨cyc n 3 (by omega) hn, cyc_type (by omega) hn, cyc_order (by omega) hn, ?_⟩
    rintro ⟨s, t, hs, ht, hst, e⟩
    rw [order_two] at hs ht
    have h : (s * t) ^ 2 = 1 := by
      rw [hst.mul_pow, pow_two, pow_two, hs.1, ht.1, one_mul]
    rw [← e] at h
    have := orderOf_dvd_of_pow_eq_one h
    rw [cyc_order (by omega) hn] at this
    omega
  have h3' : ∀ a b : Fin 3, a ≠ b →
      ¬ ∃ s t : Perm (Fin 3), orderOf s = 2 ∧ orderOf t = 2 ∧ swap a b = s * t := by
    simp only [order_two]; decide
  have prod : ∀ (G : Type _) [Group G] (s t : G), orderOf s = 2 → orderOf t = 2 → Commute s t →
      (s * t) ^ 2 = 1 ∧ (orderOf (s * t) = 1 ∨ orderOf (s * t) = 2) := by
    intro G _ s t hs ht hst
    have h : (s * t) ^ 2 = 1 := by
      have a := pow_orderOf_eq_one s
      have b := pow_orderOf_eq_one t
      rw [hs] at a
      rw [ht] at b
      rw [hst.mul_pow, a, b, one_mul]
    exact ⟨h, (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h)⟩
  refine ⟨two_involutions, fun h => h3 (h _), ?_, ?_, h3', ?_, by decide, ?_, prod, ?_, comm⟩
  · simp only [order_two, IsSwap]; decide
  · simp only [orderOf_eq_prime_iff]; decide
  · simp only [orderOf_eq_prime_iff]; decide
  · simp only [order_two]; decide
  · intro n hn h
    obtain ⟨σ, _, _, hσ⟩ := comm n (by omega)
    exact hσ (h σ)

/-! ### Exercise 22 -/

lemma conj_count {n : ℕ} (σ : Perm (Fin n)) (m : Multiset ℕ) (hm : σ.cycleType = m)
    (h : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) :
    Nat.card {τ : Perm (Fin n) | IsConj σ τ} =
      n.factorial / ((n - m.sum).factorial * m.prod *
        ∏ a ∈ m.toFinset, (m.count a).factorial) := by
  have : {τ : Perm (Fin n) | IsConj σ τ} =
      (({g | g.cycleType = m} : Finset (Perm (Fin n))) : Set (Perm (Fin n))) := by
    ext τ
    rw [Set.mem_ofPred_eq, Finset.coe_filter, Set.mem_ofPred_eq, isConj_iff_cycleType_eq, hm,
      eq_comm]
    simp
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_of_cycleType,
    Fintype.card_fin, ite_eq_left h]

def pa : Perm (Fin 8) := ⟨![5, 3, 2, 1, 7, 0, 6, 4], ![5, 3, 2, 1, 7, 0, 6, 4],
  by decide, by decide⟩
def pb : Perm (Fin 8) := ⟨![4, 5, 0, 6, 7, 3, 1, 2], ![2, 6, 7, 5, 0, 1, 3, 4],
  by decide, by decide⟩
def pc : Perm (Fin 9) := [0, 4, 8, 1].formPerm * [2, 6, 3].formPerm * [5, 7].formPerm

/-- x.grp.permutations.conjugacy.22.solution -/
theorem conjugacy22 :
    (List.ofFn (fun i => (pa i).val + 1) = [6, 4, 3, 2, 8, 1, 7, 5] ∧
      pa = swap 0 5 * swap 1 3 * swap 4 7 ∧ pa.cycleType = {2, 2, 2} ∧ Nat.card {τ : Perm (Fin 8) | IsConj pa τ} = 420) ∧
    (List.ofFn (fun i => (pb i).val + 1) = [5, 6, 1, 7, 8, 4, 2, 3] ∧
      pb = [0, 4, 7, 2].formPerm * [1, 5, 3, 6].formPerm ∧ pb.cycleType = {4, 4} ∧ Nat.card {τ : Perm (Fin 8) | IsConj pb τ} = 1260) ∧
    (pc.cycleType = {4, 3, 2} ∧ Nat.card {τ : Perm (Fin 9) | IsConj pc τ} = 15120) := by
  have ha : pa.cycleType = {2, 2, 2} := by decide
  have hb : pb.cycleType = {4, 4} := by decide
  have hc : pc.cycleType = {4, 3, 2} := by decide
  refine ⟨⟨by decide, by decide, ha, ?_⟩, ⟨by decide, by decide, hb, ?_⟩, hc, ?_⟩
  · rw [conj_count pa _ ha (by decide)]; decide
  · rw [conj_count pb _ hb (by decide)]; decide
  · rw [conj_count pc _ hc (by decide)]; decide

/-! ### Cycle notation -/

def s1 : Perm (Fin 7) := ⟨![3, 5, 0, 2, 6, 1, 4], ![2, 5, 3, 0, 6, 1, 4], by decide, by decide⟩

/-- x.grp.permutations.cycles.01.solution -/
theorem cycles01 :
    s1 = [0, 3, 2].formPerm * [1, 5].formPerm * [4, 6].formPerm ∧
    (∀ i, s1 i ≠ i) ∧
    List.ofFn (fun i => (([0, 4, 1].formPerm * [2, 6].formPerm : Perm (Fin 7)) i).val + 1) =
      [5, 1, 7, 4, 2, 6, 3] ∧
    (∀ w : Perm (Fin 4), List.ofFn (fun i => (w i).val + 1) = [2, 4, 1, 3] →
      w = [0, 1, 3, 2].formPerm) ∧
    (∃ w : Perm (Fin 4), List.ofFn (fun i => (w i).val + 1) = [2, 4, 1, 3]) ∧
    ([1, 3, 0, 2].formPerm : Perm (Fin 4)) = [0, 2, 1, 3].formPerm ∧
    ([0, 1, 3, 2].formPerm : Perm (Fin 4)) ≠ [1, 3, 0, 2].formPerm := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- x.grp.permutations.cycles.02.solution -/
theorem cycles02 :
    let p : Perm (Fin 5) := [0, 1, 2, 3].formPerm
    let q : Perm (Fin 5) := [1, 3, 4].formPerm
    -- (a), (b)
    p * q = [0, 1].formPerm * [2, 3, 4].formPerm ∧
    q * p = [0, 3].formPerm * [1, 2, 4].formPerm ∧
    -- (c): leftmost factor first
    p.trans q = q * p ∧
    -- (d)
    ([0, 1].formPerm * [0, 2].formPerm * [0, 3].formPerm : Perm (Fin 4)) = [0, 3, 2, 1].formPerm ∧
    -- (e)
    ([0, 3, 1].formPerm * [2, 4].formPerm : Perm (Fin 5))⁻¹ =
      [0, 1, 3].formPerm * [2, 4].formPerm ∧
    (p * q)⁻¹ = [0, 1].formPerm * [2, 4, 3].formPerm ∧
    q⁻¹ * p⁻¹ = (p * q)⁻¹ ∧
    p⁻¹ * q⁻¹ = [0, 3].formPerm * [1, 4, 2].formPerm ∧
    p⁻¹ * q⁻¹ ≠ (p * q)⁻¹ := by
  decide

/-- x.grp.permutations.cycles.03.solution -/
theorem cycles03 :
    let σ : Perm (Fin 3) := swap 0 1 * swap 1 2
    -- step (1) is wrong, and it applied the left factor first
    σ 0 ≠ 2 ∧ σ 0 = 1 ∧ swap (1 : Fin 3) 2 (swap 0 1 0) = 2 ∧
    -- steps (2) and (3) are right
    σ 1 = 2 ∧ σ 2 = 0 ∧
    σ = [0, 1, 2].formPerm ∧ Function.Injective σ := by
  intro σ
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, σ.injective⟩

lemma rot {X : Type*} [DecidableEq X] {k l : ℕ} (hk : 2 ≤ k) {a : Fin k → X} {b : Fin l → X}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (h : (List.ofFn a).formPerm = (List.ofFn b).formPerm) : List.ofFn a ~r List.ofFn b := by
  rcases (List.formPerm_eq_formPerm_iff (List.nodup_ofFn.2 ha) (List.nodup_ofFn.2 hb)).1 h with
    h | h
  · exact h
  · rw [List.length_ofFn] at h; omega

/-- x.grp.permutations.cycles.04.solution -/
theorem cycles04 :
    -- (a) false
    ((Function.Injective ![(0 : Fin 4), 2, 1, 3] ∧ Function.Injective ![(1 : Fin 4), 3, 0, 2] ∧
        (List.ofFn ![(0 : Fin 4), 2, 1, 3]).formPerm =
          (List.ofFn ![(1 : Fin 4), 3, 0, 2]).formPerm ∧
        ![(0 : Fin 4), 2, 1, 3] 0 ≠ ![(1 : Fin 4), 3, 0, 2] 0) ∧
      ¬ ∀ a b : Fin 4 → Fin 4, Function.Injective a → Function.Injective b →
        (List.ofFn a).formPerm = (List.ofFn b).formPerm → ∀ i, a i = b i) ∧
    -- (b) true, on any set
    (∀ (X : Type*) [DecidableEq X] (k : ℕ) (_ : 2 ≤ k) (a b : Fin k → X),
      Function.Injective a → Function.Injective b →
      (List.ofFn a).formPerm = (List.ofFn b).formPerm →
      ∃ j : ℕ, ∀ i : Fin k, b i = a ⟨(i.val + j) % k, Nat.mod_lt _ (by omega)⟩) ∧
    -- (c) false
    (([(0 : Fin 2)].formPerm = [1].formPerm ∧ [(0 : Fin 2)].formPerm = 1 ∧ (0 : Fin 2) ≠ 1) ∧
      ¬ ∀ a b : Fin 2, [a].formPerm = [b].formPerm → a = b) ∧
    -- (d) true, on any set
    (∀ (X : Type*) [DecidableEq X] (k l : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ l) (a : Fin k → X)
      (b : Fin l → X), Function.Injective a → Function.Injective b →
      (List.ofFn a).formPerm = (List.ofFn b).formPerm → k = l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun h => ?_⟩
    have := h ![0, 2, 1, 3] ![1, 3, 0, 2] (by decide) (by decide) (by decide) 0
    exact absurd this (by decide)
  · intro X _ k hk a b ha hb h
    obtain ⟨j, hj⟩ := rot hk ha hb h
    refine ⟨j, fun i => ?_⟩
    have h1 : ((List.ofFn a).rotate j)[i.val]? = (List.ofFn b)[i.val]? := by rw [hj]
    rw [List.getElem?_rotate (by simp), List.length_ofFn] at h1
    rw [List.getElem?_eq_getElem (by simpa using Nat.mod_lt _ (by omega)),
      List.getElem?_eq_getElem (by simp)] at h1
    simpa using h1.symm
  · refine ⟨⟨by simp, by simp, by decide⟩, fun h => ?_⟩
    exact absurd (h 0 1 (by simp)) (by decide)
  · intro X _ k l hk _ a b ha hb h
    simpa using (rot hk ha hb h).perm.length_eq

end Arche.Lessons.Sol.L3.B38
