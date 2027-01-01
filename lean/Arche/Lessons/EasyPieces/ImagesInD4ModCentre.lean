import Mathlib

/-! Certificate of `x.grp.homs.kernels-and-projections.02.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.ImagesInD4ModCentre

open scoped Pointwise

namespace Ex55

abbrev D4 := DihedralGroup 4

/-- The rotation `r = (1 2 3 4)`. -/
def r : D4 := DihedralGroup.r 1

/-- The reflection `s = (2 4)`. -/
def s : D4 := DihedralGroup.sr 0

/-- The subgroup `N = {e, r^2}`. -/
def N : Subgroup D4 := Subgroup.zpowers (r ^ 2)

instance N_normal : N.Normal := by
  have hN : N = Subgroup.center D4 := by
    rw [show N = Subgroup.zpowers (DihedralGroup.r (4 / 2 : ℕ)) by
      simp [N, r]]
    exact (DihedralGroup.center_eq_closure_of_even_ne_two (n := 4)
      (by decide) (by decide)).symm
  rw [hN]
  infer_instance

def H0 : Subgroup D4 := ⊥
def H_r2 : Subgroup D4 := N
def H_s : Subgroup D4 := Subgroup.zpowers s
def H_r2s : Subgroup D4 := Subgroup.zpowers (r ^ 2 * s)
def H_rs : Subgroup D4 := Subgroup.zpowers (r * s)
def H_r3s : Subgroup D4 := Subgroup.zpowers (r ^ 3 * s)
def H_r : Subgroup D4 := Subgroup.zpowers r
def V : Subgroup D4 := Subgroup.closure ({1, r ^ 2, s, r ^ 2 * s} : Set D4)
def W : Subgroup D4 := Subgroup.closure ({1, r ^ 2, r * s, r ^ 3 * s} : Set D4)

/-- The ten listed subgroups of `D4`. -/
def tenSubgroups : List (Subgroup D4) :=
  [H0, H_r2, H_s, H_r2s, H_rs, H_r3s, H_r, V, W, ⊤]

/-- The quotient projection `π : D4 → D4/N`. -/
def proj : D4 →* D4 ⧸ N := QuotientGroup.mk' N

/-- The image of a subgroup as a subset of the quotient. -/
def img (A : Subgroup D4) : Set (D4 ⧸ N) := proj '' (A : Set D4)

def I0 : Set (D4 ⧸ N) := {1}
def Ir : Set (D4 ⧸ N) := {1, proj r}
def Is : Set (D4 ⧸ N) := {1, proj s}
def Irs : Set (D4 ⧸ N) := {1, proj (r * s)}
def Itop : Set (D4 ⧸ N) := Set.univ

def fiveImages : List (Set (D4 ⧸ N)) := [I0, Ir, Is, Irs, Itop]

/-! ## Small general lemmas -/

lemma zpowers_set_eq_pair {G : Type*} [Group G] {x : G}
    (hx : x ^ 2 = 1) :
    (Subgroup.zpowers x : Set G) = ({1, x} : Set G) := by
  ext y
  constructor
  · intro hy
    rw [Subgroup.coe_zpowers] at hy
    obtain ⟨k, rfl⟩ := hy
    change x ^ k ∈ ({1, x} : Set G)
    have hmod : x ^ k = x ^ (k % (2 : ℤ)) := zpow_eq_zpow_emod' (x := x) k hx
    rw [hmod]
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  · intro hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy
    · rw [hy]; exact Subgroup.one_mem _
    · rw [hy]; exact Subgroup.mem_zpowers x

lemma zpowers_set_eq_four {G : Type*} [Group G] {x : G}
    (hx : x ^ 4 = 1) :
    (Subgroup.zpowers x : Set G) = ({1, x, x ^ 2, x ^ 3} : Set G) := by
  ext y
  constructor
  · intro hy
    rw [Subgroup.coe_zpowers] at hy
    obtain ⟨k, rfl⟩ := hy
    change x ^ k ∈ ({1, x, x ^ 2, x ^ 3} : Set G)
    have hmod : x ^ k = x ^ (k % (4 : ℤ)) := zpow_eq_zpow_emod' (x := x) k hx
    rw [hmod]
    have hnonneg : 0 ≤ k % (4 : ℤ) := Int.emod_nonneg k (by norm_num)
    have hlt : k % (4 : ℤ) < (4 : ℤ) := Int.emod_lt_of_pos k (by norm_num)
    have hcases : k % (4 : ℤ) = 0 ∨ k % (4 : ℤ) = 1 ∨
        k % (4 : ℤ) = 2 ∨ k % (4 : ℤ) = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  · intro hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy | hy | hy
    · rw [hy]; exact Subgroup.one_mem _
    · rw [hy]; exact Subgroup.mem_zpowers x
    · rw [hy]; exact Subgroup.npow_mem_zpowers x 2
    · rw [hy]; exact Subgroup.npow_mem_zpowers x 3

lemma closure_eq_of_set {G : Type*} [Group G] {s : Set G}
    (h1 : (1 : G) ∈ s)
    (hmul : ∀ x ∈ s, ∀ y ∈ s, x * y ∈ s)
    (hinv : ∀ x ∈ s, x⁻¹ ∈ s) :
    (Subgroup.closure s : Set G) = s := by
  apply Set.Subset.antisymm
  · intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact hy
    | one => exact h1
    | mul x y _ _ ihx ihy => exact hmul x ihx y ihy
    | inv x _ ihx => exact hinv x ihx
  · exact Subgroup.subset_closure

/-! ## Concrete facts about `D4` -/

lemma d4_card : Nat.card D4 = 8 := by
  rw [DihedralGroup.nat_card]

lemma r_pow_four : r ^ 4 = 1 := by decide
lemma r_sq_ne_one : r ^ 2 ≠ 1 := by decide
lemma r_sq_sq : (r ^ 2) ^ 2 = 1 := by decide
lemma s_sq : s ^ 2 = 1 := by decide
lemma r2s_sq : (r ^ 2 * s) ^ 2 = 1 := by decide
lemma rs_sq : (r * s) ^ 2 = 1 := by decide
lemma r3s_sq : (r ^ 3 * s) ^ 2 = 1 := by decide
lemma s_ne_one : s ≠ 1 := by decide
lemma r2s_ne_one : r ^ 2 * s ≠ 1 := by decide
lemma rs_ne_one : r * s ≠ 1 := by decide
lemma r3s_ne_one : r ^ 3 * s ≠ 1 := by decide

lemma d4_involutions :
    ∀ x : D4, x ^ 2 = 1 → x ≠ 1 →
      x = r ^ 2 ∨ x = s ∨ x = r ^ 2 * s ∨ x = r * s ∨ x = r ^ 3 * s := by
  decide

lemma d4_order_four_elements :
    ∀ x : D4, x ^ 4 = 1 → x ^ 2 ≠ 1 → x = r ∨ x = r ^ 3 := by
  decide

lemma four_involution_classification :
    ∀ a b : D4,
      a ^ 2 = 1 → b ^ 2 = 1 → a ≠ 1 → b ≠ 1 → a ≠ b →
      (a * b) ^ 2 = 1 →
      ((a = r ^ 2 ∧ (b = s ∨ b = r ^ 2 * s ∨ b = r * s ∨ b = r ^ 3 * s)) ∨
       (b = r ^ 2 ∧ (a = s ∨ a = r ^ 2 * s ∨ a = r * s ∨ a = r ^ 3 * s)) ∨
       (a = s ∧ b = r ^ 2 * s) ∨ (a = r ^ 2 * s ∧ b = s) ∨
       (a = r * s ∧ b = r ^ 3 * s) ∨ (a = r ^ 3 * s ∧ b = r * s)) := by
  decide

lemma nat_card_subgroup_eq_ncard {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H = (H : Set G).ncard := by
  simpa using Nat.card_coe_set_eq (H : Set G)

/-! ## Carriers of the ten subgroups -/

lemma H0_set : (H0 : Set D4) = ({1} : Set D4) := by
  ext x
  simp [H0]

lemma H_r2_set : (H_r2 : Set D4) = ({1, r ^ 2} : Set D4) := by
  rw [H_r2, N]
  exact zpowers_set_eq_pair r_sq_sq

lemma H_s_set : (H_s : Set D4) = ({1, s} : Set D4) := by
  rw [H_s]
  exact zpowers_set_eq_pair s_sq

lemma H_r2s_set : (H_r2s : Set D4) = ({1, r ^ 2 * s} : Set D4) := by
  rw [H_r2s]
  exact zpowers_set_eq_pair r2s_sq

lemma H_rs_set : (H_rs : Set D4) = ({1, r * s} : Set D4) := by
  rw [H_rs]
  exact zpowers_set_eq_pair rs_sq

lemma H_r3s_set : (H_r3s : Set D4) = ({1, r ^ 3 * s} : Set D4) := by
  rw [H_r3s]
  exact zpowers_set_eq_pair r3s_sq

lemma H_r_set : (H_r : Set D4) = ({1, r, r ^ 2, r ^ 3} : Set D4) := by
  rw [H_r]
  exact zpowers_set_eq_four r_pow_four

lemma V_set : (V : Set D4) = ({1, r ^ 2, s, r ^ 2 * s} : Set D4) := by
  rw [V]
  apply closure_eq_of_set
  · simp
  · intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

lemma W_set : (W : Set D4) = ({1, r ^ 2, r * s, r ^ 3 * s} : Set D4) := by
  rw [W]
  apply closure_eq_of_set
  · simp
  · intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

lemma H0_card : Nat.card H0 = 1 := by
  rw [nat_card_subgroup_eq_ncard, H0_set, Set.ncard_singleton]

lemma H_r2_card : Nat.card H_r2 = 2 := by
  rw [nat_card_subgroup_eq_ncard, H_r2_set, Set.ncard_pair (by decide : (1 : D4) ≠ r ^ 2)]

lemma H_s_card : Nat.card H_s = 2 := by
  rw [nat_card_subgroup_eq_ncard, H_s_set, Set.ncard_pair (by decide : (1 : D4) ≠ s)]

lemma H_r2s_card : Nat.card H_r2s = 2 := by
  rw [nat_card_subgroup_eq_ncard, H_r2s_set, Set.ncard_pair (by decide : (1 : D4) ≠ r ^ 2 * s)]

lemma H_rs_card : Nat.card H_rs = 2 := by
  rw [nat_card_subgroup_eq_ncard, H_rs_set, Set.ncard_pair (by decide : (1 : D4) ≠ r * s)]

lemma H_r3s_card : Nat.card H_r3s = 2 := by
  rw [nat_card_subgroup_eq_ncard, H_r3s_set, Set.ncard_pair (by decide : (1 : D4) ≠ r ^ 3 * s)]

lemma H_r_card : Nat.card H_r = 4 := by
  rw [nat_card_subgroup_eq_ncard, H_r_set]
  have h1 : (1 : D4) ∉ ({r, r ^ 2, r ^ 3} : Set D4) := by decide
  have h2 : r ∉ ({r ^ 2, r ^ 3} : Set D4) := by decide
  have h3 : r ^ 2 ∉ ({r ^ 3} : Set D4) := by decide
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

lemma V_card : Nat.card V = 4 := by
  rw [nat_card_subgroup_eq_ncard, V_set]
  have h1 : (1 : D4) ∉ ({r ^ 2, s, r ^ 2 * s} : Set D4) := by decide
  have h2 : r ^ 2 ∉ ({s, r ^ 2 * s} : Set D4) := by decide
  have h3 : s ∉ ({r ^ 2 * s} : Set D4) := by decide
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

lemma W_card : Nat.card W = 4 := by
  rw [nat_card_subgroup_eq_ncard, W_set]
  have h1 : (1 : D4) ∉ ({r ^ 2, r * s, r ^ 3 * s} : Set D4) := by decide
  have h2 : r ^ 2 ∉ ({r * s, r ^ 3 * s} : Set D4) := by decide
  have h3 : r * s ∉ ({r ^ 3 * s} : Set D4) := by decide
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
    Set.ncard_insert_of_notMem h3, Set.ncard_singleton]

lemma top_card : Nat.card (⊤ : Subgroup D4) = 8 := by
  rw [Subgroup.card_top, d4_card]


/-! ## Finite enumeration of the subgroups -/

noncomputable def carrierFinset (H : Subgroup D4) : Finset D4 := by
  classical
  exact Finset.univ.filter (fun x => x ∈ H)

def cf0 : Finset D4 := {1}
def cf_r2 : Finset D4 := {1, r ^ 2}
def cf_s : Finset D4 := {1, s}
def cf_r2s : Finset D4 := {1, r ^ 2 * s}
def cf_rs : Finset D4 := {1, r * s}
def cf_r3s : Finset D4 := {1, r ^ 3 * s}
def cf_r : Finset D4 := {1, r, r ^ 2, r ^ 3}
def cf_V : Finset D4 := {1, r ^ 2, s, r ^ 2 * s}
def cf_W : Finset D4 := {1, r ^ 2, r * s, r ^ 3 * s}
def cf_top : Finset D4 :=
  {1, r, r ^ 2, r ^ 3, s, r ^ 2 * s, r * s, r ^ 3 * s}

set_option maxRecDepth 20000 in
lemma finset_carrier_classification :
    ∀ S : Finset D4,
      (1 : D4) ∈ S →
      (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) →
      (∀ x ∈ S, x⁻¹ ∈ S) →
      S = cf0 ∨ S = cf_r2 ∨ S = cf_s ∨ S = cf_r2s ∨ S = cf_rs ∨
        S = cf_r3s ∨ S = cf_r ∨ S = cf_V ∨ S = cf_W ∨ S = cf_top := by
  decide

lemma mem_carrierFinset {H : Subgroup D4} {x : D4} :
    x ∈ carrierFinset H ↔ x ∈ H := by
  classical
  simp [carrierFinset]

lemma mem_subgroup_set_iff {H : Subgroup D4} {s : Set D4}
    (h : (H : Set D4) = s) (x : D4) : x ∈ H ↔ x ∈ s := by
  change x ∈ (H : Set D4) ↔ x ∈ s
  rw [h]

lemma mem_cf_top (x : D4) : x ∈ cf_top := by
  revert x
  decide

lemma carrierFinset_injective (H K : Subgroup D4)
    (h : carrierFinset H = carrierFinset K) : H = K := by
  classical
  ext x
  have hx := Finset.ext_iff.mp h x
  simpa [carrierFinset] using hx

lemma carrierFinset_H0 : carrierFinset H0 = cf0 := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H0_set]
  simp [cf0]

lemma carrierFinset_H_r2 : carrierFinset H_r2 = cf_r2 := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H_r2_set]
  simp [cf_r2]

lemma carrierFinset_H_s : carrierFinset H_s = cf_s := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H_s_set]
  simp [cf_s]

lemma carrierFinset_H_r2s : carrierFinset H_r2s = cf_r2s := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H_r2s_set]
  simp [cf_r2s]

lemma carrierFinset_H_rs : carrierFinset H_rs = cf_rs := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H_rs_set]
  simp [cf_rs]

lemma carrierFinset_H_r3s : carrierFinset H_r3s = cf_r3s := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H_r3s_set]
  simp [cf_r3s]

lemma carrierFinset_H_r : carrierFinset H_r = cf_r := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff H_r_set]
  simp [cf_r]

lemma carrierFinset_V : carrierFinset V = cf_V := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff V_set]
  simp [cf_V]

lemma carrierFinset_W : carrierFinset W = cf_W := by
  ext x
  rw [mem_carrierFinset, mem_subgroup_set_iff W_set]
  simp [cf_W]

lemma carrierFinset_top : carrierFinset (⊤ : Subgroup D4) = cf_top := by
  ext x
  rw [mem_carrierFinset]
  exact ⟨fun _ => mem_cf_top x, fun _ => Subgroup.mem_top x⟩

lemma subgroup_classification (H : Subgroup D4) :
    H = H0 ∨ H = H_r2 ∨ H = H_s ∨ H = H_r2s ∨ H = H_rs ∨
      H = H_r3s ∨ H = H_r ∨ H = V ∨ H = W ∨ H = ⊤ := by
  classical
  have h1 : (1 : D4) ∈ carrierFinset H := by
    simp [carrierFinset]
  have hmul : ∀ x ∈ carrierFinset H, ∀ y ∈ carrierFinset H,
      x * y ∈ carrierFinset H := by
    intro x hx y hy
    simp only [carrierFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    exact H.mul_mem hx hy
  have hinv : ∀ x ∈ carrierFinset H, x⁻¹ ∈ carrierFinset H := by
    intro x hx
    simp only [carrierFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact H.inv_mem hx
  have hcases := finset_carrier_classification (carrierFinset H) h1 hmul hinv
  rcases hcases with h | h | h | h | h | h | h | h | h | h
  · left; exact carrierFinset_injective H H0 (by rw [h, carrierFinset_H0])
  · right; left; exact carrierFinset_injective H H_r2 (by rw [h, carrierFinset_H_r2])
  · right; right; left; exact carrierFinset_injective H H_s (by rw [h, carrierFinset_H_s])
  · right; right; right; left
    exact carrierFinset_injective H H_r2s (by rw [h, carrierFinset_H_r2s])
  · right; right; right; right; left
    exact carrierFinset_injective H H_rs (by rw [h, carrierFinset_H_rs])
  · right; right; right; right; right; left
    exact carrierFinset_injective H H_r3s (by rw [h, carrierFinset_H_r3s])
  · right; right; right; right; right; right; left
    exact carrierFinset_injective H H_r (by rw [h, carrierFinset_H_r])
  · right; right; right; right; right; right; right; left
    exact carrierFinset_injective H V (by rw [h, carrierFinset_V])
  · right; right; right; right; right; right; right; right; left
    exact carrierFinset_injective H W (by rw [h, carrierFinset_W])
  · right; right; right; right; right; right; right; right; right
    exact carrierFinset_injective H ⊤ (by rw [h, carrierFinset_top])

lemma mem_tenSubgroups (H : Subgroup D4) : H ∈ tenSubgroups := by
  rcases subgroup_classification H with h | h | h | h | h | h | h | h | h | h <;>
    simp [tenSubgroups, h]

lemma tenSubgroups_nodup : tenSubgroups.Nodup := by
  apply List.Nodup.of_map carrierFinset
  have hmap : tenSubgroups.map carrierFinset =
      [cf0, cf_r2, cf_s, cf_r2s, cf_rs, cf_r3s, cf_r, cf_V, cf_W, cf_top] := by
    simp [tenSubgroups, carrierFinset_H0, carrierFinset_H_r2, carrierFinset_H_s,
      carrierFinset_H_r2s, carrierFinset_H_rs, carrierFinset_H_r3s,
      carrierFinset_H_r, carrierFinset_V, carrierFinset_W, carrierFinset_top]
  rw [hmap]
  decide

/-! ## The quotient map and cosets -/

lemma N_set : (N : Set D4) = ({1, r ^ 2} : Set D4) := H_r2_set

lemma proj_eq_iff (x y : D4) :
    proj x = proj y ↔ x = y ∨ x = y * r ^ 2 := by
  unfold proj
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨z, hz, hxy⟩
    have hz' : z ∈ ({1, r ^ 2} : Set D4) := (mem_subgroup_set_iff N_set z).mp hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl
    · left; simpa using hxy
    · right
      have hr22 : r ^ 2 * r ^ 2 = 1 := by decide
      calc x = x * (r ^ 2 * r ^ 2) := by rw [hr22, mul_one]
        _ = (x * r ^ 2) * r ^ 2 := by rw [mul_assoc]
        _ = y * r ^ 2 := by rw [hxy]
  · rintro (hxy | hxy)
    · exact ⟨1, N.one_mem, by simpa using hxy⟩
    · refine ⟨r ^ 2, ?_, ?_⟩
      · exact Subgroup.mem_zpowers (r ^ 2)
      · have hr22 : r ^ 2 * r ^ 2 = 1 := by decide
        calc x * r ^ 2 = (y * r ^ 2) * r ^ 2 := by rw [hxy]
          _ = y * (r ^ 2 * r ^ 2) := by rw [mul_assoc]
          _ = y := by rw [hr22, mul_one]

lemma proj_r2_eq_one : proj (r ^ 2) = 1 := by
  rw [show (1 : D4 ⧸ N) = proj 1 from (proj.map_one).symm, proj_eq_iff]
  right
  decide

lemma proj_r3_eq_proj_r : proj (r ^ 3) = proj r := by
  rw [proj_eq_iff]; right; decide

lemma proj_r2s_eq_proj_s : proj (r ^ 2 * s) = proj s := by
  rw [proj_eq_iff]; right; decide

lemma proj_r3s_eq_proj_rs : proj (r ^ 3 * s) = proj (r * s) := by
  rw [proj_eq_iff]; right; decide

lemma proj_r_ne_one : proj r ≠ 1 := by
  rw [show (1 : D4 ⧸ N) = proj 1 from (proj.map_one).symm, Ne, proj_eq_iff]
  decide

lemma proj_s_ne_one : proj s ≠ 1 := by
  rw [show (1 : D4 ⧸ N) = proj 1 from (proj.map_one).symm, Ne, proj_eq_iff]
  decide

lemma proj_rs_ne_one : proj (r * s) ≠ 1 := by
  rw [show (1 : D4 ⧸ N) = proj 1 from (proj.map_one).symm, Ne, proj_eq_iff]
  decide

lemma proj_r_ne_proj_s : proj r ≠ proj s := by
  rw [Ne, proj_eq_iff]
  decide

lemma proj_r_ne_proj_rs : proj r ≠ proj (r * s) := by
  rw [Ne, proj_eq_iff]
  decide

lemma proj_s_ne_proj_rs : proj s ≠ proj (r * s) := by
  rw [Ne, proj_eq_iff]
  decide

lemma proj_s_ne_proj_r : proj s ≠ proj r := proj_r_ne_proj_s.symm

lemma preimage_proj_singleton (a : D4) :
    proj ⁻¹' ({proj a} : Set (D4 ⧸ N)) = ({a, a * r ^ 2} : Set D4) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, proj_eq_iff]

lemma preimage_proj_pair (a b : D4) :
    proj ⁻¹' ({proj a, proj b} : Set (D4 ⧸ N)) =
      ({a, a * r ^ 2, b, b * r ^ 2} : Set D4) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, proj_eq_iff]
  tauto

lemma preimage_I0 : proj ⁻¹' I0 = (H_r2 : Set D4) := by
  rw [I0, show ({1} : Set (D4 ⧸ N)) = {proj 1} from by rw [proj.map_one]]
  rw [preimage_proj_singleton 1, H_r2_set]
  simp

lemma preimage_Ir : proj ⁻¹' Ir = (H_r : Set D4) := by
  have h1 : ({1, proj r} : Set (D4 ⧸ N)) = {proj 1, proj r} := by simp
  rw [Ir, h1, preimage_proj_pair 1 r, H_r_set]
  have h : r * r ^ 2 = r ^ 3 := by decide
  rw [h]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_mul]
  tauto

lemma preimage_Is : proj ⁻¹' Is = (V : Set D4) := by
  have h1 : ({1, proj s} : Set (D4 ⧸ N)) = {proj 1, proj s} := by simp
  rw [Is, h1, preimage_proj_pair 1 s, V_set]
  have h : s * r ^ 2 = r ^ 2 * s := by decide
  rw [h]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_mul]

lemma preimage_Irs : proj ⁻¹' Irs = (W : Set D4) := by
  have h1 : ({1, proj (r * s)} : Set (D4 ⧸ N)) = {proj 1, proj (r * s)} := by simp
  rw [Irs, h1, preimage_proj_pair 1 (r * s), W_set]
  have h : (r * s) * r ^ 2 = r ^ 3 * s := by decide
  rw [h]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, one_mul]

lemma preimage_Itop : proj ⁻¹' Itop = ((⊤ : Subgroup D4) : Set D4) := by
  simp [Itop]

lemma preimage_singleton_one :
    proj ⁻¹' ({1} : Set (D4 ⧸ N)) = ({1, r ^ 2} : Set D4) := by
  simpa [I0, H_r2_set] using preimage_I0

lemma preimage_singleton_proj_r :
    proj ⁻¹' ({proj r} : Set (D4 ⧸ N)) = ({r, r ^ 3} : Set D4) := by
  rw [preimage_proj_singleton r]
  have h : r * r ^ 2 = r ^ 3 := by decide
  rw [h]

lemma preimage_singleton_proj_s :
    proj ⁻¹' ({proj s} : Set (D4 ⧸ N)) = ({s, r ^ 2 * s} : Set D4) := by
  rw [preimage_proj_singleton s]
  have h : s * r ^ 2 = r ^ 2 * s := by decide
  rw [h]

lemma preimage_singleton_proj_rs :
    proj ⁻¹' ({proj (r * s)} : Set (D4 ⧸ N)) = ({r * s, r ^ 3 * s} : Set D4) := by
  rw [preimage_proj_singleton (r * s)]
  have h : (r * s) * r ^ 2 = r ^ 3 * s := by decide
  rw [h]

/-! ## Images of the ten subgroups -/

lemma img_H0 : img H0 = I0 := by
  simp [img, I0, H0_set]

lemma img_H_r2 : img H_r2 = I0 := by
  simp [img, I0, H_r2_set, proj_r2_eq_one]

lemma img_H_r : img H_r = Ir := by
  simp [img, Ir, H_r_set, proj_r2_eq_one, proj_r3_eq_proj_r]

lemma img_H_s : img H_s = Is := by
  simp [img, Is, H_s_set]

lemma img_H_r2s : img H_r2s = Is := by
  simp [img, Is, H_r2s_set, proj_r2s_eq_proj_s]

lemma img_V : img V = Is := by
  simp [img, Is, V_set, proj_r2_eq_one, proj_r2s_eq_proj_s]

lemma img_H_rs : img H_rs = Irs := by
  simp [img, Irs, H_rs_set]

lemma img_H_r3s : img H_r3s = Irs := by
  simp [img, Irs, H_r3s_set, proj_r3s_eq_proj_rs]

lemma img_W : img W = Irs := by
  simp [img, Irs, W_set, proj_r2_eq_one, proj_r3s_eq_proj_rs]

lemma img_top : img (⊤ : Subgroup D4) = Itop := by
  ext q
  constructor
  · intro _
    exact Set.mem_univ q
  · intro _
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (N := N) q
    exact ⟨x, Subgroup.mem_top x, hx⟩

lemma set_ne_of_mem_not_mem {T U : Set (D4 ⧸ N)} {q : D4 ⧸ N}
    (hT : q ∈ T) (hU : q ∉ U) : T ≠ U := fun h => hU (h ▸ hT)

lemma mem_Ir_proj_r : proj r ∈ Ir := by
  simp [Ir]

lemma mem_Is_proj_s : proj s ∈ Is := by
  simp [Is]

lemma mem_Irs_proj_rs : proj (r * s) ∈ Irs := by
  simp [Irs]

lemma I0_ne_Ir : I0 ≠ Ir :=
  (set_ne_of_mem_not_mem (T := Ir) (U := I0) (q := proj r)
    mem_Ir_proj_r (by
      simp only [I0, Set.mem_singleton_iff]
      exact proj_r_ne_one)).symm

lemma I0_ne_Is : I0 ≠ Is :=
  (set_ne_of_mem_not_mem (T := Is) (U := I0) (q := proj s)
    mem_Is_proj_s (by
      simp only [I0, Set.mem_singleton_iff]
      exact proj_s_ne_one)).symm

lemma I0_ne_Irs : I0 ≠ Irs :=
  (set_ne_of_mem_not_mem (T := Irs) (U := I0) (q := proj (r * s))
    mem_Irs_proj_rs (by
      simp only [I0, Set.mem_singleton_iff]
      exact proj_rs_ne_one)).symm

lemma I0_ne_Itop : I0 ≠ Itop :=
  (set_ne_of_mem_not_mem (T := Itop) (U := I0) (q := proj r)
    (Set.mem_univ _) (by
      simp only [I0, Set.mem_singleton_iff]
      exact proj_r_ne_one)).symm

lemma Ir_ne_Is : Ir ≠ Is :=
  set_ne_of_mem_not_mem (T := Ir) (U := Is) (q := proj r)
    mem_Ir_proj_r (by
      simp only [Is, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨proj_r_ne_one, proj_r_ne_proj_s⟩)

lemma Ir_ne_Irs : Ir ≠ Irs :=
  set_ne_of_mem_not_mem (T := Ir) (U := Irs) (q := proj r)
    mem_Ir_proj_r (by
      simp only [Irs, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨proj_r_ne_one, proj_r_ne_proj_rs⟩)

lemma Ir_ne_Itop : Ir ≠ Itop :=
  (set_ne_of_mem_not_mem (T := Itop) (U := Ir) (q := proj s)
    (Set.mem_univ _) (by
      simp only [Ir, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨proj_s_ne_one, proj_s_ne_proj_r⟩)).symm

lemma Is_ne_Irs : Is ≠ Irs :=
  set_ne_of_mem_not_mem (T := Is) (U := Irs) (q := proj s)
    mem_Is_proj_s (by
      simp only [Irs, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨proj_s_ne_one, proj_s_ne_proj_rs⟩)

lemma Is_ne_Itop : Is ≠ Itop :=
  (set_ne_of_mem_not_mem (T := Itop) (U := Is) (q := proj r)
    (Set.mem_univ _) (by
      simp only [Is, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨proj_r_ne_one, proj_r_ne_proj_s⟩)).symm

lemma Irs_ne_Itop : Irs ≠ Itop :=
  (set_ne_of_mem_not_mem (T := Itop) (U := Irs) (q := proj r)
    (Set.mem_univ _) (by
      simp only [Irs, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨proj_r_ne_one, proj_r_ne_proj_rs⟩)).symm

lemma fiveImages_nodup_of_pairwise
    (h01 : I0 ≠ Ir) (h02 : I0 ≠ Is) (h03 : I0 ≠ Irs) (h04 : I0 ≠ Itop)
    (h12 : Ir ≠ Is) (h13 : Ir ≠ Irs) (h14 : Ir ≠ Itop)
    (h23 : Is ≠ Irs) (h24 : Is ≠ Itop) (h34 : Irs ≠ Itop) :
    fiveImages.Nodup := by
  simp [fiveImages, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

/-! ## General image/supremum and cardinality formulas -/

lemma le_of_img_eq {B : Subgroup D4} {T : Set (D4 ⧸ N)}
    {C : Subgroup D4} (himg : img B = T) (hpre : proj ⁻¹' T = (C : Set D4)) :
    B ≤ C := by
  intro b hb
  have hbpre : b ∈ proj ⁻¹' T := by
    rw [← himg]
    exact ⟨b, hb, rfl⟩
  rw [hpre] at hbpre
  exact hbpre


lemma N_le_H_r2 : N ≤ H_r2 := le_rfl

lemma N_le_H_r : N ≤ H_r := by
  intro x hx
  have hx' : x ∈ ({1, r ^ 2} : Set D4) := by
    rw [← N_set]
    exact hx
  have hy : x ∈ ({1, r, r ^ 2, r ^ 3} : Set D4) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' ⊢
    rcases hx' with rfl | rfl <;> simp
  exact (mem_subgroup_set_iff H_r_set x).mpr hy

lemma N_le_V : N ≤ V := by
  intro x hx
  have hx' : x ∈ ({1, r ^ 2} : Set D4) := by
    rw [← N_set]
    exact hx
  have hy : x ∈ ({1, r ^ 2, s, r ^ 2 * s} : Set D4) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' ⊢
    rcases hx' with rfl | rfl <;> simp
  exact (mem_subgroup_set_iff V_set x).mpr hy

lemma N_le_W : N ≤ W := by
  intro x hx
  have hx' : x ∈ ({1, r ^ 2} : Set D4) := by
    rw [← N_set]
    exact hx
  have hy : x ∈ ({1, r ^ 2, r * s, r ^ 3 * s} : Set D4) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx' ⊢
    rcases hx' with rfl | rfl <;> simp
  exact (mem_subgroup_set_iff W_set x).mpr hy

lemma contains_N_iff (A : Subgroup D4) :
    N ≤ A ↔ A = H_r2 ∨ A = H_r ∨ A = V ∨ A = W ∨ A = ⊤ := by
  constructor
  · intro hNA
    have hNmem : r ^ 2 ∈ N := Subgroup.mem_zpowers (r ^ 2)
    have hA2 : r ^ 2 ∈ A := hNA hNmem
    rcases subgroup_classification A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have h2 : r ^ 2 ∈ ({1} : Set D4) := (mem_subgroup_set_iff H0_set (r ^ 2)).mp hA2
      simp at h2
      exact r_sq_ne_one h2
    · left; rfl
    · exfalso
      have h2 : r ^ 2 ∈ ({1, s} : Set D4) := (mem_subgroup_set_iff H_s_set (r ^ 2)).mp hA2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h | h
      · exact r_sq_ne_one h
      · exact (by decide : r ^ 2 ≠ s) h
    · exfalso
      have h2 : r ^ 2 ∈ ({1, r ^ 2 * s} : Set D4) :=
        (mem_subgroup_set_iff H_r2s_set (r ^ 2)).mp hA2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h | h
      · exact r_sq_ne_one h
      · exact (by decide : r ^ 2 ≠ r ^ 2 * s) h
    · exfalso
      have h2 : r ^ 2 ∈ ({1, r * s} : Set D4) :=
        (mem_subgroup_set_iff H_rs_set (r ^ 2)).mp hA2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h | h
      · exact r_sq_ne_one h
      · exact (by decide : r ^ 2 ≠ r * s) h
    · exfalso
      have h2 : r ^ 2 ∈ ({1, r ^ 3 * s} : Set D4) :=
        (mem_subgroup_set_iff H_r3s_set (r ^ 2)).mp hA2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
      rcases h2 with h | h
      · exact r_sq_ne_one h
      · exact (by decide : r ^ 2 ≠ r ^ 3 * s) h
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; rfl
    · right; right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact le_rfl
    · exact N_le_H_r
    · exact N_le_V
    · exact N_le_W
    · exact le_top

lemma preimage_img_eq_sup (A : Subgroup D4) :
    proj ⁻¹' img A = ((A ⊔ N : Subgroup D4) : Set D4) := by
  have hmap : img A = (A.map proj : Set (D4 ⧸ N)) := (Subgroup.coe_map proj A).symm
  rw [hmap, ← Subgroup.coe_comap (A.map proj) proj]
  have hcom : Subgroup.comap proj (A.map proj) = N ⊔ A := by
    simpa [proj] using QuotientGroup.comap_map_mk' N A
  rw [hcom, sup_comm]

lemma img_sup_N (A : Subgroup D4) : img (A ⊔ N) = img A := by
  have hsurj : Function.Surjective proj := fun q => by
    simpa [proj] using QuotientGroup.mk'_surjective (N := N) q
  exact (Set.preimage_injective.mpr hsurj) (by
    rw [preimage_img_eq_sup (A ⊔ N), preimage_img_eq_sup A,
      sup_eq_left.mpr le_sup_right])

lemma mul_N_eq_sup (A : Subgroup D4) :
    (A : Set D4) * (N : Set D4) = ((A ⊔ N : Subgroup D4) : Set D4) :=
  (Subgroup.mul_normal A N).symm

lemma N_le_sup_N (A : Subgroup D4) : N ≤ A ⊔ N := le_sup_right

lemma le_sup_N_of_img_eq (A B : Subgroup D4) (h : img B = img A) :
    B ≤ A ⊔ N := by
  intro b hb
  have hbpre : b ∈ proj ⁻¹' img A := by
    change proj b ∈ img A
    rw [← h]
    exact ⟨b, hb, rfl⟩
  rwa [preimage_img_eq_sup] at hbpre

lemma img_eq_iff_sup_eq (A B : Subgroup D4) :
    img A = img B ↔ A ⊔ N = B ⊔ N := by
  constructor
  · intro h
    apply SetLike.coe_injective
    have hpre : proj ⁻¹' img A = proj ⁻¹' img B := by rw [h]
    rw [preimage_img_eq_sup A, preimage_img_eq_sup B] at hpre
    exact hpre
  · intro h
    rw [← img_sup_N A, ← img_sup_N B, h]

lemma largest_iff_contains_N (A : Subgroup D4) :
    (∀ B : Subgroup D4, img B = img A → B ≤ A) ↔ N ≤ A := by
  constructor
  · intro h
    exact le_trans le_sup_right (h (A ⊔ N) (img_sup_N A))
  · intro hN B hB
    have hle := le_sup_N_of_img_eq A B hB
    rwa [sup_eq_left.mpr hN] at hle

lemma quotient_card : Nat.card (D4 ⧸ N) = 4 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  rw [d4_card] at h
  have hN : Nat.card N = 2 := H_r2_card
  rw [hN] at h
  omega

lemma fiber_card (q : D4 ⧸ N) :
    Nat.card (proj ⁻¹' ({q} : Set (D4 ⧸ N))) = 2 := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (N := N) q
  have hpre : proj ⁻¹' ({q} : Set (D4 ⧸ N)) = ({a, a * r ^ 2} : Set D4) := by
    rw [← ha]
    exact preimage_proj_singleton a
  have hne : a ≠ a * r ^ 2 := by
    intro h
    have h1 : (1 : D4) = r ^ 2 := by
      calc (1 : D4) = a⁻¹ * a := (inv_mul_cancel a).symm
        _ = a⁻¹ * (a * r ^ 2) := by rw [← h]
        _ = (a⁻¹ * a) * r ^ 2 := by rw [mul_assoc]
        _ = r ^ 2 := by simp
    exact r_sq_ne_one h1.symm
  rw [hpre, Nat.card_coe_set_eq, Set.ncard_pair hne]

lemma card_image_eq (A : Subgroup D4) :
    Nat.card (A.map proj) = Nat.card (A ⊔ N : Subgroup D4) / 2 := by
  have h := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient N (A : Set D4)
  rw [← Subgroup.mul_normal A N] at h
  have hN : Nat.card N = 2 := H_r2_card
  rw [hN] at h
  have himg : (((A : Set D4).image ((↑) : D4 → D4 ⧸ N)) : Set (D4 ⧸ N)) =
      (A.map proj : Set (D4 ⧸ N)) := by
    rw [Subgroup.coe_map]
    rfl
  rw [himg] at h
  simp only [Nat.card_coe_set_eq] at h
  rw [← nat_card_subgroup_eq_ncard (A ⊔ N : Subgroup D4)] at h
  rw [← nat_card_subgroup_eq_ncard (A.map proj)] at h
  have h' : Nat.card (A ⊔ N : Subgroup D4) = 2 * Nat.card (A.map proj) := h
  rw [h']
  exact (Nat.mul_div_cancel_left (Nat.card (A.map proj)) (by decide : 0 < 2)).symm

end Ex55

open Ex55

theorem main :
    -- N and r, s
    (N : Set D4) = ({1, r ^ 2} : Set D4) ∧

    -- the ten subgroups and their orders/carriers
    (∀ H : Subgroup D4, H ∈ tenSubgroups) ∧
    tenSubgroups.Nodup ∧
    Nat.card H0 = 1 ∧
    Nat.card H_r2 = 2 ∧
    Nat.card H_s = 2 ∧
    Nat.card H_r2s = 2 ∧
    Nat.card H_rs = 2 ∧
    Nat.card H_r3s = 2 ∧
    Nat.card H_r = 4 ∧
    Nat.card V = 4 ∧
    Nat.card W = 4 ∧
    Nat.card (⊤ : Subgroup D4) = 8 ∧
    (H0 : Set D4) = ({1} : Set D4) ∧
    (H_r2 : Set D4) = ({1, r ^ 2} : Set D4) ∧
    (H_s : Set D4) = ({1, s} : Set D4) ∧
    (H_r2s : Set D4) = ({1, r ^ 2 * s} : Set D4) ∧
    (H_rs : Set D4) = ({1, r * s} : Set D4) ∧
    (H_r3s : Set D4) = ({1, r ^ 3 * s} : Set D4) ∧
    (H_r : Set D4) = ({1, r, r ^ 2, r ^ 3} : Set D4) ∧
    (V : Set D4) = ({1, r ^ 2, s, r ^ 2 * s} : Set D4) ∧
    (W : Set D4) = ({1, r ^ 2, r * s, r ^ 3 * s} : Set D4) ∧
    (⊤ : Subgroup D4) = ⊤ ∧

    -- the image of each of the ten subgroups
    img H0 = I0 ∧
    img H_r2 = I0 ∧
    img H_r = Ir ∧
    img H_s = Is ∧
    img H_r2s = Is ∧
    img V = Is ∧
    img H_rs = Irs ∧
    img H_r3s = Irs ∧
    img W = Irs ∧
    img (⊤ : Subgroup D4) = Itop ∧

    -- there are exactly five distinct images
    fiveImages.Nodup ∧
    (I0 ≠ Ir ∧ I0 ≠ Is ∧ I0 ≠ Irs ∧ I0 ≠ Itop ∧
      Ir ≠ Is ∧ Ir ≠ Irs ∧ Ir ≠ Itop ∧
      Is ≠ Irs ∧ Is ≠ Itop ∧ Irs ≠ Itop) ∧

    -- the cosets of N
    (proj ⁻¹' ({1} : Set (D4 ⧸ N)) = ({1, r ^ 2} : Set D4)) ∧
    (proj ⁻¹' ({proj r} : Set (D4 ⧸ N)) = ({r, r ^ 3} : Set D4)) ∧
    (proj ⁻¹' ({proj s} : Set (D4 ⧸ N)) = ({s, r ^ 2 * s} : Set D4)) ∧
    (proj ⁻¹' ({proj (r * s)} : Set (D4 ⧸ N)) =
      ({r * s, r ^ 3 * s} : Set D4)) ∧

    -- an image is the set of cosets met by the subgroup
    (∀ (A : Subgroup D4) (q : D4 ⧸ N), q ∈ img A ↔ ∃ a ∈ A, proj a = q) ∧

    -- largest subgroup in each common-image class
    (∀ B : Subgroup D4, img B = I0 → B ≤ H_r2) ∧
    (∀ B : Subgroup D4, img B = Ir → B ≤ H_r) ∧
    (∀ B : Subgroup D4, img B = Is → B ≤ V) ∧
    (∀ B : Subgroup D4, img B = Irs → B ≤ W) ∧
    (∀ B : Subgroup D4, img B = Itop → B ≤ ⊤) ∧
    (N ≤ H_r2 ∧ N ≤ H_r ∧ N ≤ V ∧ N ≤ W ∧ N ≤ ⊤) ∧
    (∀ A : Subgroup D4,
      N ≤ A ↔ A = H_r2 ∨ A = H_r ∨ A = V ∨ A = W ∨ A = ⊤) ∧

    -- the general image-preimage and normalization formulas, specialised to D4
    (∀ A : Subgroup D4, proj ⁻¹' img A = ((A ⊔ N : Subgroup D4) : Set D4)) ∧
    (∀ A : Subgroup D4, img (A ⊔ N) = img A) ∧
    (∀ A : Subgroup D4,
      ((A : Set D4) * (N : Set D4)) = ((A ⊔ N : Subgroup D4) : Set D4)) ∧
    (∀ A : Subgroup D4, N ≤ A ⊔ N) ∧
    (∀ A B : Subgroup D4, img B = img A → B ≤ A ⊔ N) ∧
    (∀ A B : Subgroup D4, img A = img B ↔ A ⊔ N = B ⊔ N) ∧
    (∀ A : Subgroup D4, (∀ B : Subgroup D4, img B = img A → B ≤ A) ↔ N ≤ A) ∧

    -- orders of images and coset fibers
    (∀ q : D4 ⧸ N, Nat.card (proj ⁻¹' ({q} : Set (D4 ⧸ N))) = 2) ∧
    (∀ A : Subgroup D4,
      Nat.card (A.map proj) = Nat.card (A ⊔ N : Subgroup D4) / 2) ∧
    Nat.card (D4 ⧸ N) = 4 := by
  refine ⟨
    N_set,
    mem_tenSubgroups,
    tenSubgroups_nodup,
    H0_card, H_r2_card, H_s_card, H_r2s_card, H_rs_card, H_r3s_card,
    H_r_card, V_card, W_card, top_card,
    H0_set, H_r2_set, H_s_set, H_r2s_set, H_rs_set, H_r3s_set,
    H_r_set, V_set, W_set, rfl,
    img_H0, img_H_r2, img_H_r, img_H_s, img_H_r2s, img_V,
    img_H_rs, img_H_r3s, img_W, img_top,
    fiveImages_nodup_of_pairwise I0_ne_Ir I0_ne_Is I0_ne_Irs I0_ne_Itop
      Ir_ne_Is Ir_ne_Irs Ir_ne_Itop Is_ne_Irs Is_ne_Itop Irs_ne_Itop,
    ⟨I0_ne_Ir, I0_ne_Is, I0_ne_Irs, I0_ne_Itop,
      Ir_ne_Is, Ir_ne_Irs, Ir_ne_Itop,
      Is_ne_Irs, Is_ne_Itop, Irs_ne_Itop⟩,
    preimage_singleton_one, preimage_singleton_proj_r,
    preimage_singleton_proj_s, preimage_singleton_proj_rs,
    by intro A q; simp [img],
    fun B hB => le_of_img_eq hB preimage_I0,
    fun B hB => le_of_img_eq hB preimage_Ir,
    fun B hB => le_of_img_eq hB preimage_Is,
    fun B hB => le_of_img_eq hB preimage_Irs,
    fun _ _ => le_top,
    ⟨N_le_H_r2, N_le_H_r, N_le_V, N_le_W, le_top⟩,
    contains_N_iff,
    preimage_img_eq_sup,
    img_sup_N,
    mul_N_eq_sup,
    N_le_sup_N,
    le_sup_N_of_img_eq,
    img_eq_iff_sup_eq,
    largest_iff_contains_N,
    fiber_card,
    card_image_eq,
    quotient_card⟩

end Arche.Lessons.EasyPieces.ImagesInD4ModCentre
