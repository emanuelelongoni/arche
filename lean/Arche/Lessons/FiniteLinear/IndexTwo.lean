import Arche.Lessons.FiniteLinear.SupportB

/-!
# Restriction to a subgroup of index two (`grp.finite-linear.index-two`)
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.IndexTwo
open Representation Module _root_.Arche.Lessons.Induction.Support SupportB
open _root_.Arche.Lessons.Induction.Clifford (cj cj_irr cj_val)
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable {G : Type*} [Group G]

/-- The restriction of a function to a subgroup. -/
def Res (N : Subgroup G) (f : G → ℂ) : N → ℂ := fun y => f y.1

/-- A homomorphism to `{1, -1}` as a complex function. -/
def sgn (η : G →* ℤˣ) : G → ℂ := fun g => ((η g : ℤ) : ℂ)

/-- The homomorphism to `{1, -1}` with the kernel `N` exists and is unique. -/
lemma sign_exists (N : Subgroup G) (hN : N.index = 2) : ∃! η : G →* ℤˣ, η.ker = N := by
  have key (a b : G) : a * b ∈ N ↔ (a ∈ N ↔ b ∈ N) := Subgroup.mul_mem_iff_of_index_two hN
  let η : G →* ℤˣ := MonoidHom.mk' (fun g => if g ∈ N then 1 else -1) fun a b => by
    by_cases ha : a ∈ N <;> by_cases hb : b ∈ N <;> simp [key, ha, hb]
  have hη : η.ker = N := by
    ext g
    change (if g ∈ N then (1 : ℤˣ) else -1) = 1 ↔ _
    by_cases hg : g ∈ N <;> simp [hg]
  refine ⟨η, hη, fun μ hμ => MonoidHom.ext fun g => ?_⟩
  change μ.ker = N at hμ
  have h : μ g = 1 ↔ η g = 1 := by rw [← MonoidHom.mem_ker, ← MonoidHom.mem_ker, hμ, hη]
  rcases Int.units_eq_one_or (μ g) with a | a <;> rcases Int.units_eq_one_or (η g) with b | b <;>
    simp_all

lemma sgn_in {N : Subgroup G} {η : G →* ℤˣ} (hη : η.ker = N) {g : G} (h : g ∈ N) :
    sgn η g = 1 := by
  rw [← hη, MonoidHom.mem_ker] at h
  simp [sgn, h]

lemma sgn_out {N : Subgroup G} {η : G →* ℤˣ} (hη : η.ker = N) {g : G} (h : g ∉ N) :
    sgn η g = -1 := by
  rw [← hη, MonoidHom.mem_ker] at h
  simp [sgn, (Int.units_eq_one_or (η g)).resolve_left h]

lemma sgn_inv (η : G →* ℤˣ) (g : G) : sgn η g⁻¹ = sgn η g := by
  simp [sgn]

lemma sgn_sq (η : G →* ℤˣ) (g : G) : sgn η g * sgn η g = 1 := by
  rcases Int.units_eq_one_or (η g) with a | a <;> simp [sgn, a]

lemma sgn_mul_sgn (η : G →* ℤˣ) (f : G → ℂ) : sgn η * (sgn η * f) = f := by
  ext g; simp only [Pi.mul_apply, ← mul_assoc, sgn_sq, one_mul]

/-- `η` is the character of a representation of degree one. -/
lemma sgn_char (η : G →* ℤˣ) : sgn η ∈ Chars ℂ G := by
  let L : Representation ℂ G ℂ := (Algebra.lmul ℂ ℂ).toMonoidHom.comp
    (((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp η)
  have : L.character = sgn η := by
    ext g
    have : L g = sgn η g • LinearMap.id := by ext; simp [L, sgn]
    rw [character, this, map_smul, LinearMap.trace_id]; simp
  rw [← this]
  exact char_mem _

variable [Finite G] {N : Subgroup G} {η : G →* ℤˣ}

/-- Step 1, the first assertion: `ηχ` is an irreducible character. -/
lemma twist_irr (η : G →* ℤˣ) {χ : G → ℂ} (h : χ ∈ Irr ℂ G) : sgn η * χ ∈ Irr ℂ G := by
  obtain ⟨n, _, hn⟩ := irr_one h
  refine irr_of_norm (chars_virt (chars_mul (sgn_char η) (irr_sub h))) ?_ (n := n)
    (by simp [sgn, hn])
  rw [← pr_self h]
  unfold pr
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Pi.mul_apply, sgn_inv]
  linear_combination (χ g * χ g⁻¹) * sgn_sq η g

omit [Finite G] in
lemma res_chars (N : Subgroup G) {f : G → ℂ} (h : f ∈ Chars ℂ G) : Res N f ∈ Chars ℂ N :=
  chars_comp N.subtype h

/-- Step 1: the function `1 + η` is `2` on `N` and `0` outside, and `|G| = 2|N|`. -/
lemma formula (hN : N.index = 2) (hη : η.ker = N) (a b : G → ℂ) :
    pr (Res N a) (Res N b) = pr a b + pr a (sgn η * b) := by
  have hc : (Nat.card G : ℂ) = 2 * Nat.card N := by
    rw [← N.card_mul_index, hN]; push_cast; ring
  have h0 : (Nat.card N : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 : ∑ y : N, a y * b (y⁻¹ : N) = ∑ g : G, if g ∈ N then a g * b g⁻¹ else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun g => by simp) (fun g => a g * b g⁻¹)).symm
  have h2 : ∑ g : G, (1 + sgn η g) * (a g * b g⁻¹) = 2 * ∑ y : N, a y * b (y⁻¹ : N) := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ N
    · rw [sgn_in hη hg, ite_eq_left hg]; ring
    · rw [sgn_out hη hg]; simp [hg]
  have h3 : ∑ g : G, a g * b g⁻¹ + ∑ g : G, a g * (sgn η * b) g⁻¹ =
      ∑ g : G, (1 + sgn η g) * (a g * b g⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Pi.mul_apply, sgn_inv]; ring
  unfold pr Res
  rw [← mul_add, h3, h2, hc]
  field_simp

/-- Step 2, the first case. -/
lemma irreducible (hN : N.index = 2) (hη : η.ker = N) {χ : G → ℂ} (h : χ ∈ Irr ℂ G)
    (ne : sgn η * χ ≠ χ) : Res N χ ∈ Irr ℂ N := by
  obtain ⟨n, _, hn⟩ := irr_one h
  refine irr_of_norm (chars_virt (res_chars N (irr_sub h))) ?_ (n := n) hn
  rw [formula hN hη, pr_self h, pr_irr_irr h (twist_irr η h), ite_eq_right (Ne.symm ne), add_zero]

/-- Step 2, the second case. -/
lemma two_parts (hN : N.index = 2) (hη : η.ker = N) {χ : G → ℂ} (h : χ ∈ Irr ℂ G)
    (e : sgn η * χ = χ) :
    ∃ ψ₁ ∈ Irr ℂ N, ∃ ψ₂ ∈ Irr ℂ N, ψ₁ ≠ ψ₂ ∧ Res N χ = ψ₁ + ψ₂ :=
  norm_two (res_chars N (irr_sub h)) (by rw [formula hN hη, e, pr_self h]; norm_num)

/-- Step 3, the formula `Res Ind ψ = ψ + ψ^g` for `g` outside `N`. -/
lemma res_ind (hN : N.index = 2) [nN : N.Normal] {ψ : N → ℂ} (hψ : ψ ∈ Irr ℂ N) {g : G} (hg : g ∉ N) :
    Res N (ind N.subtype ψ) = ψ + cj ψ g := by
  ext y
  have hc : (Nat.card G : ℂ) = 2 * Nat.card N := by
    rw [← N.card_mul_index, hN]; push_cast; ring
  have h0 : (Nat.card N : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have cls (z y : N) : ψ (z * y * z⁻¹) = ψ y := virt_conj (irr_virt hψ) z y
  have val (a : G) : (if m : a * y.1 * a⁻¹ ∈ N then ψ ⟨a * y.1 * a⁻¹, m⟩ else 0) =
      if a ∈ N then ψ y else cj ψ g y := by
    rw [dite_eq_left (nN.conj_mem _ y.2 a)]
    split_ifs with ha
    · exact cls ⟨a, ha⟩ y
    · have hm : a * g⁻¹ ∈ N := by
        rw [Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff]
        exact iff_of_false ha hg
      refine (congrArg ψ (Subtype.ext ?_)).trans (cls ⟨a * g⁻¹, hm⟩ (MulAut.conjNormal g y))
      simp [MulAut.conjNormal_apply, mul_assoc]
  have cN : ((Finset.univ.filter fun a : G => a ∈ N).card : ℂ) = Nat.card N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have cO : ((Finset.univ.filter fun a : G => a ∉ N).card : ℂ) = Nat.card N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (fun a => a ∈ N)
    have : ((Finset.univ.filter fun a : G => a ∈ N).card : ℂ) +
        (Finset.univ.filter fun a : G => a ∉ N).card = Nat.card G := by
      rw [Nat.card_eq_fintype_card]; exact_mod_cast this
    rw [cN, hc] at this
    linear_combination this
  change ind N.subtype ψ y.1 = _
  rw [ind_subgroup, Finset.sum_congr rfl fun a _ => val a, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, cN, cO, Pi.add_apply]
  field_simp

/-- Step 3: the two parts have the same degree. -/
lemma same_degree (hN : N.index = 2) {χ : G → ℂ} (h : χ ∈ Irr ℂ G) {ψ₁ ψ₂ : N → ℂ}
    (h₁ : ψ₁ ∈ Irr ℂ N) (h₂ : ψ₂ ∈ Irr ℂ N) (ne : ψ₁ ≠ ψ₂) (e : Res N χ = ψ₁ + ψ₂) :
    ψ₁ 1 = ψ₂ 1 := by
  have : N.Normal := Subgroup.normal_of_index_eq_two hN
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra! q
    rw [(Subgroup.eq_top_iff' N).mpr q, Subgroup.index_top] at hN
    omega
  have i₁ := cj_irr N h₁ g
  have i₂ := cj_irr N h₂ g
  -- `Res χ` is not changed by `ψ ↦ ψ^g`
  have inv : cj ψ₁ g + cj ψ₂ g = ψ₁ + ψ₂ := by
    rw [← e]
    have : cj (Res N χ) g = Res N χ := by
      ext y; exact virt_conj (irr_virt h) g y.1
    rw [← this, e]; rfl
  have p := congrArg (fun f => pr f ψ₂) inv
  simp only [pr_add] at p
  rw [pr_irr_irr i₁ h₂, pr_irr_irr i₂ h₂, pr_irr_irr h₁ h₂, pr_self h₂, ite_eq_right ne] at p
  by_cases c : cj ψ₁ g = ψ₂
  · rw [← c, cj_val]
  · -- otherwise `ψ₂^g = ψ₂` and `ψ₁^g = ψ₁`
    have c₂ : cj ψ₂ g = ψ₂ := by
      by_contra q
      simp [c, q] at p
    have c₁ : cj ψ₁ g = ψ₁ := by rw [c₂] at inv; exact add_right_cancel inv
    have r : Res N (ind N.subtype ψ₁) = ψ₁ + ψ₁ := by rw [res_ind hN h₁ hg, c₁]
    -- by Frobenius reciprocity `χ` occurs in `Ind ψ₁`
    have occ : Occurs χ (ind N.subtype ψ₁) := by
      rw [occurs_iff (chars_ind _ (irr_sub h₁)) h,
        reciprocity _ _ _ fun g x => virt_conj (irr_virt h) g x]
      change pr ψ₁ (Res N χ) ≠ 0
      rw [e, pr_add_right, pr_self h₁, pr_irr_irr h₁ h₂, ite_eq_right ne]
      norm_num
    obtain ⟨d, hd, hd'⟩ := occ
    -- so `Res χ` has only `ψ₁` as irreducible part
    have q : ψ₁ + ψ₁ = ψ₁ + ψ₂ + Res N d := by rw [← r, ← e, hd']; rfl
    obtain ⟨n, hn⟩ := pr_chars_nat (res_chars N hd) h₂
    have q' := congrArg (fun f => pr f ψ₂) q
    simp only [pr_add] at q'
    rw [hn, pr_irr_irr h₁ h₂, ite_eq_right ne, pr_self h₂] at q'
    have : 0 = 1 + n := by exact_mod_cast (by linear_combination q' : (0 : ℂ) = 1 + n)
    omega

/-- Step 4, part (c). -/
lemma no_common (hN : N.index = 2) (hη : η.ker = N) {χ χ' : G → ℂ} (h : χ ∈ Irr ℂ G)
    (h' : χ' ∈ Irr ℂ G) (n₁ : χ' ≠ χ) (n₂ : χ' ≠ sgn η * χ) {ψ : N → ℂ} (hψ : ψ ∈ Irr ℂ N) :
    ¬ (Occurs ψ (Res N χ) ∧ Occurs ψ (Res N χ')) := by
  rintro ⟨⟨c, hc, e⟩, ⟨c', hc', e'⟩⟩
  have z : pr (Res N χ) (Res N χ') = 0 := by
    rw [formula hN hη, pr_irr_irr h h', pr_irr_irr h (twist_irr η h'), ite_eq_right (Ne.symm n₁),
      ite_eq_right, add_zero]
    intro q
    apply n₂
    rw [q, sgn_mul_sgn]
  -- the product of two sums of irreducible characters with a common part is not zero
  obtain ⟨m, hm⟩ := pr_chars_nat hc hψ
  obtain ⟨m', hm'⟩ := pr_chars_nat hc' hψ
  obtain ⟨k, s, hs, rfl⟩ := decompose hc'
  have : ∃ l : ℕ, pr c (∑ i, s i) = l := by
    choose l hl using fun i => pr_chars_nat hc (hs i)
    refine ⟨∑ i, l i, ?_⟩
    rw [pr_symm, pr_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [pr_symm, hl]
  obtain ⟨l, hl⟩ := this
  rw [e, e', pr_add, pr_add_right, pr_add_right, pr_self hψ, hm, hl, pr_symm ψ, hm'] at z
  have : 1 + m' + (m + l) = 0 := by exact_mod_cast z
  omega

/-- Step 4, part (d). -/
lemma every (N : Subgroup G) {ψ : N → ℂ} (hψ : ψ ∈ Irr ℂ N) :
    ∃ χ ∈ Irr ℂ G, Occurs ψ (Res N χ) := by
  obtain ⟨n, hn, e⟩ := irr_one hψ
  have h1 : ind N.subtype ψ 1 ≠ 0 := by
    rw [ind_one _ N.subtype_injective, e]
    have a : (Nat.card N : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have b : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero a) b) c
  obtain ⟨χ, hχ, p⟩ := exists_occurs (chars_ind N.subtype (irr_sub hψ)) h1
  refine ⟨χ, hχ, (occurs_iff (res_chars N (irr_sub hχ)) hψ).mpr ?_⟩
  rw [reciprocity _ _ _ fun g x => virt_conj (irr_virt hχ) g x, pr_symm] at p
  exact p

/-- `grp.finite-linear.index-two.proof`. Let `N` have index two in the finite group `G`. There is
exactly one homomorphism `η : G → {1, -1}` with the kernel `N`. For irreducible characters `χ`, `χ'`
the function `ηχ` is an irreducible character and
`⟨Res χ, Res χ'⟩ = ⟨χ, χ'⟩ + ⟨χ, ηχ'⟩`. (a) If `ηχ ≠ χ`, then `Res χ` is irreducible.
(b) If `ηχ = χ`, then `Res χ` is the sum of two different irreducible characters of the same degree.
(c) If `χ'` is neither `χ` nor `ηχ`, the restrictions have no common irreducible part.
(d) Every irreducible character of `N` occurs in some `Res χ`. -/
theorem indexTwo (N : Subgroup G) (hN : N.index = 2) :
    (∃! η : G →* ℤˣ, η.ker = N) ∧ ∀ η : G →* ℤˣ, η.ker = N →
    (∀ χ ∈ Irr ℂ G, sgn η * χ ∈ Irr ℂ G) ∧
    (∀ χ ∈ Irr ℂ G, ∀ χ' ∈ Irr ℂ G,
      ip (Res N χ) (Res N χ') = ip χ χ' + ip χ (sgn η * χ')) ∧
    (∀ χ ∈ Irr ℂ G, sgn η * χ ≠ χ → Res N χ ∈ Irr ℂ N) ∧
    (∀ χ ∈ Irr ℂ G, sgn η * χ = χ → ∃ ψ₁ ∈ Irr ℂ N, ∃ ψ₂ ∈ Irr ℂ N,
      ψ₁ ≠ ψ₂ ∧ ψ₁ 1 = ψ₂ 1 ∧ Res N χ = ψ₁ + ψ₂) ∧
    (∀ χ ∈ Irr ℂ G, ∀ χ' ∈ Irr ℂ G, χ' ≠ χ → χ' ≠ sgn η * χ →
      ∀ ψ ∈ Irr ℂ N, ¬ (Occurs ψ (Res N χ) ∧ Occurs ψ (Res N χ'))) ∧
    ∀ ψ ∈ Irr ℂ N, ∃ χ ∈ Irr ℂ G, Occurs ψ (Res N χ) := by
  refine ⟨sign_exists N hN, fun η hη => ⟨fun χ h => twist_irr η h, fun χ _ χ' h' => ?_,
    fun χ h => irreducible hN hη h, fun χ h e => ?_,
    fun χ h χ' h' n₁ n₂ ψ hψ => no_common hN hη h h' n₁ n₂ hψ, fun ψ hψ => every N hψ⟩⟩
  · rw [ip_eq_pr _ (chars_virt (res_chars N (irr_sub h'))), ip_eq_pr _ (irr_virt h'),
      ip_eq_pr _ (irr_virt (twist_irr η h')), formula hN hη]
  · obtain ⟨ψ₁, h₁, ψ₂, h₂, ne, q⟩ := two_parts hN hη h e
    exact ⟨ψ₁, h₁, ψ₂, h₂, ne, same_degree hN h h₁ h₂ ne q, q⟩

end Arche.Lessons.FiniteLinear.IndexTwo
