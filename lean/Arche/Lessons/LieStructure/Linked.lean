import Arche.Lessons.LieStructure.Composition

/-! `ring.lie-structure.weyl-character.proof`, step 4: the set `P` is finite, and the triangular
system between the characters of `M(ν)` and `V(ν)` is solved. -/
namespace Arche.Lessons.LieStructure.Linked
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights
  CasimirValue VermaCharacter LieStructure.Irreducible Finiteness Pieces LieStructure.Composition HighestWeight
  FormalSums
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

include hL hH in
/-- Finitely many `μ` with integral values `μ(h_i)` have a bounded length. -/
lemma finite_ball (hb : IsBase a P) (r : ℝ) :
    {μ : Dual ℂ H | (∀ i, ∃ z : ℤ, μ (cow hL hH (a i)) = z) ∧ q hL hH μ ≤ r}.Finite := by
  choose p hp p' using fun i => rational_self hL hH (hb.sub (hb.mem i))
  let R : ι → ℤ := fun i => ⌈(r + p i) / p i⌉
  refine Set.Finite.of_injOn (f := fun μ i => ⌊(μ (cow hL hH (a i))).re⌋)
    (t := Set.pi Set.univ fun i => Set.Icc (-R i) (R i)) (fun μ h i _ => ?_) (fun μ h ν h' e => ?_)
    (Set.Finite.pi fun i => Set.finite_Icc _ _)
  · obtain ⟨z, hz⟩ := h.1 i
    simp only [hz, Complex.intCast_re, Int.floor_intCast]
    have bd := h.2
    have mr : μ ∈ E H := mem_real hL hH hb fun j => by
      obtain ⟨z, hz⟩ := h.1 j
      exact ⟨z, by rw [hz]; norm_cast⟩
    have ar : a i ∈ E H := Submodule.subset_span (hb.sub (hb.mem i))
    have p0 : (0 : ℝ) < p i := by exact_mod_cast hp i
    have f1 : form hL hH μ (a i) = ((z * p i / 2 : ℝ) : ℂ) := by
      have := cow_form hL hH (hb.sub (hb.mem i)) μ
      rw [hz, p' i] at this
      push_cast
      linear_combination -this / 2
    have ex (c : ℝ) : form hL hH (μ + (c : ℂ) • a i) (μ + (c : ℂ) • a i) =
        form hL hH μ μ + ((c * (z * p i) + c ^ 2 * p i : ℝ) : ℂ) := by
      have c1 := form_comm hL hH (a i) μ
      have c2 := p' i
      rw [f1] at c1
      push_cast at c1 ⊢
      simp only [form_eq, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        smul_eq_mul] at c1 c2 f1 ⊢
      push_cast at f1
      linear_combination c * f1 + c * c1 + c ^ 2 * c2
    have p1 (c : ℝ) : 0 ≤ q hL hH μ + (c * (z * p i) + c ^ 2 * p i) := by
      have := (positive hL hH ((E H).add_mem mr ((E H).smul_mem c ar))).1
      change 0 ≤ (form hL hH (μ + (c : ℂ) • a i) (μ + (c : ℂ) • a i)).re at this
      rw [ex, Complex.add_re, Complex.ofReal_re] at this
      exact this
    have u1 := p1 1
    have u2 := p1 (-1)
    have top : (r + p i) / p i ≤ R i := Int.le_ceil _
    constructor
    · have : (-(R i : ℝ)) ≤ z := by
        have : -((r + p i) / p i) ≤ z := by
          rw [← neg_div, div_le_iff₀ p0]; nlinarith
        linarith
      exact_mod_cast this
    · have : (z : ℝ) ≤ R i := by
        have : (z : ℝ) ≤ (r + p i) / p i := by
          rw [le_div_iff₀ p0]; nlinarith
        linarith
      exact_mod_cast this
  · refine ext_cow hL hH hb fun i => ?_
    obtain ⟨z, hz⟩ := h.1 i
    obtain ⟨z', hz'⟩ := h'.1 i
    have := congrFun e i
    simp only [hz, hz', Complex.intCast_re, Int.floor_intCast] at this
    rw [hz, hz', this]

include hL hH in
lemma cone_int (hb : IsBase a P) {l : Dual ℂ H} (int : ∀ i, ∃ z : ℤ, l (cow hL hH (a i)) = z)
    (k : ι → ℕ) (j : ι) : ∃ z : ℤ, (l - ∑ i, k i • a i) (cow hL hH (a j)) = z := by
  obtain ⟨m, hm⟩ := int j
  choose w hw using fun i => simple_int hL hH hb i j
  refine ⟨m - ∑ i, k i * w i, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, hw, hm]
  push_cast; simp

/-- Step 4: the set `P` is finite. -/
theorem linked_finite (hb : IsBase a P) {l : Dual ℂ H}
    (int : ∀ i, ∃ z : ℤ, l (cow hL hH (a i)) = z) : (linked hL hH a P l).Finite := by
  refine ((finite_ball hL hH hb (q hL hH (l + rho P))).preimage
    (f := fun μ => μ + rho P) (add_left_injective _).injOn).subset ?_
  rintro μ ⟨⟨k, rfl⟩, e⟩
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := cone_int hL hH hb int k i
    exact ⟨z + 1, by rw [LinearMap.add_apply, hz, rho_cow hL hH hb]; push_cast; rfl⟩
  · rw [c, c, sub_left_inj] at e
    exact (congrArg Complex.re e).le

variable {hL hH}

lemma linked_self (l : Dual ℂ H) : l ∈ linked hL hH a P l := ⟨⟨0, by simp⟩, rfl⟩

lemma linked_trans {l μ ν : Dual ℂ H} (h : μ ∈ linked hL hH a P l) (h' : ν ∈ linked hL hH a P μ) :
    ν ∈ linked hL hH a P l := by
  obtain ⟨⟨k, rfl⟩, e⟩ := h
  obtain ⟨⟨m, rfl⟩, e'⟩ := h'
  exact ⟨⟨k + m, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel⟩, e'.trans e⟩

omit [FiniteDimensional ℂ L] in
lemma cone_antisymm (hb : IsBase a P) {μ ν : Dual ℂ H} {k m : ι → ℕ} (h : μ = ν - ∑ i, k i • a i)
    (h' : ν = μ - ∑ i, m i • a i) : μ = ν := by
  have s : ∑ i, (k + m) i • a i = ∑ i, (0 : ι → ℕ) i • a i := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero]
    have : ∑ i, k i • a i = ν - μ := by rw [h]; abel
    rw [this]
    have : ∑ i, m i • a i = μ - ν := by rw [h']; abel
    rw [this]; abel
  have := hb.injective s
  rw [h, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
  have := congrFun this i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  rw [show k i = 0 by omega, zero_smul]

lemma ways_zero (hb : IsBase a P) : ways P (0 : Dual ℂ H) = 1 := by
  obtain ⟨h0, -, pos⟩ := height hb
  rw [ways, Nat.card_eq_one_iff_unique]
  have z (m : Multiset (Dual ℂ H)) (hm : ∀ x ∈ m, x ∈ P) (s : m.sum = 0) : m = 0 := by
    have key : ∀ m : Multiset (Dual ℂ H), (∀ x ∈ m, x ∈ P) → ∃ n : ℕ, m.card ≤ n ∧ m.sum h0 = n := by
      intro m
      induction m using Multiset.induction_on with
      | empty => exact fun _ => ⟨0, by simp⟩
      | cons x m ih =>
        intro hm
        obtain ⟨n, hn, e⟩ := ih fun y hy => hm y (Multiset.mem_cons_of_mem hy)
        obtain ⟨r, r0, hr⟩ := pos x (hm x (Multiset.mem_cons_self x m))
        exact ⟨r + n, by rw [Multiset.card_cons]; omega, by
          rw [Multiset.sum_cons, LinearMap.add_apply, hr, e]; push_cast; rfl⟩
    obtain ⟨n, hn, e⟩ := key m hm
    rw [s, LinearMap.zero_apply] at e
    have : n = 0 := by exact_mod_cast e.symm
    exact Multiset.card_eq_zero.mp (by omega)
  exact ⟨⟨fun m m' => Subtype.ext ((z _ m.2.1 m.2.2).trans (z _ m'.2.1 m'.2.2).symm)⟩,
    ⟨0, by simp, by simp⟩⟩

/-- Step 4: `ch V(ν)` is a combination of the characters `ch M(μ)` with integral coefficients, and
the coefficient of `ch M(ν)` is 1. -/
theorem inversion (hb : IsBase a P) {κ : Type u} [Fintype κ] {x y : κ → L}
    (cas : IsCasimir hL hH P x y) {m : Dual ℂ H → Dual ℂ H → ℕ} (hm : IsMult (L := L) P m)
    {l : Dual ℂ H} (F : Finset (Dual ℂ H)) (hF : ∀ μ, μ ∈ F ↔ μ ∈ linked hL hH a P l) (n : ℕ) :
    ∀ ν ∈ F, (linked hL hH a P ν).ncard = n → ∃ C : Dual ℂ H → ℤ, C ν = 1 ∧
      (∀ μ, C μ ≠ 0 → μ ∈ linked hL hH a P ν) ∧
      ∀ σ, (m ν σ : ℤ) = ∑ μ ∈ F, C μ * ways P (μ - σ) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ν hν hn
    have sub : linked hL hH a P ν ⊆ F := fun μ hμ => (hF μ).mpr (linked_trans ((hF ν).mp hν) hμ)
    have fin : (linked hL hH a P ν).Finite := F.finite_toSet.subset sub
    let G := fin.toFinset
    have hG (μ) : μ ∈ G ↔ μ ∈ linked hL hH a P ν := fin.mem_toFinset
    obtain ⟨M, _, _, _, _, v, hv, gv, chM⟩ := exists_verma_character hL hH hb ν
    obtain ⟨b, h⟩ := composition hb cas hm G hG _ M (good_of_gen hb cas hv gv) rfl
    simp only [chM] at h
    have low (μ) (hμ : μ ∈ linked hL hH a P ν) (ne : μ ≠ ν) : ν ∉ linked hL hH a P μ := by
      intro h'
      obtain ⟨⟨k, hk⟩, -⟩ := hμ
      obtain ⟨⟨k', hk'⟩, -⟩ := h'
      exact ne (cone_antisymm hb hk hk')
    have mz (μ) (hμ : μ ∈ G.erase ν) : m μ ν = 0 := by
      rw [Finset.mem_erase, hG] at hμ
      obtain ⟨⟨k, hk⟩, -⟩ := hμ.2
      obtain ⟨V, _, _, _, _, _, w, hw⟩ := exists_irreducible hL hH hb μ
      obtain ⟨e, f, g⟩ := exists_gen hL hH hb
      rw [← hm μ V w hw]
      by_contra ne
      obtain ⟨z, hz, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := wt H V ν) (fun b => ne (by rw [b, finrank_bot]))
      obtain ⟨k', hk', -⟩ := weight_form hL hH hb g hw nz hz
      exact hμ.1 (cone_antisymm hb hk hk')
    have nG : ν ∈ G := (hG ν).mpr (linked_self ν)
    have b1 : b ν = 1 := by
      have := h ν
      rw [sub_self, ways_zero hb, ← Finset.add_sum_erase G _ nG,
        Finset.sum_eq_zero (fun μ hμ => by rw [mz μ hμ, mul_zero]), add_zero] at this
      exact Nat.eq_one_of_mul_eq_one_right this.symm
    have ex (μ) (hμ : μ ∈ G.erase ν) : ∃ C : Dual ℂ H → ℤ,
        (∀ τ, C τ ≠ 0 → τ ∈ linked hL hH a P μ) ∧
        ∀ σ, (m μ σ : ℤ) = ∑ τ ∈ F, C τ * ways P (τ - σ) := by
      rw [Finset.mem_erase, hG] at hμ
      have ss : linked hL hH a P μ ⊂ linked hL hH a P ν :=
        ⟨fun τ hτ => linked_trans hμ.2 hτ, fun h => low μ hμ.2 hμ.1 (h (linked_self ν))⟩
      obtain ⟨C, -, h1, h2⟩ := ih _ (hn ▸ Set.ncard_lt_ncard ss fin) μ (sub hμ.2) rfl
      exact ⟨C, h1, h2⟩
    choose! C hC1 hC2 using ex
    refine ⟨fun τ => (if τ = ν then 1 else 0) - ∑ μ ∈ G.erase ν, b μ * C μ τ, ?_, ?_, fun σ => ?_⟩
    · simp only [if_true]
      rw [Finset.sum_eq_zero, sub_zero]
      intro μ hμ
      have : C μ ν = 0 := by
        by_contra ne
        have := hC1 μ hμ ν ne
        rw [Finset.mem_erase, hG] at hμ
        exact low μ hμ.2 hμ.1 this
      rw [this, mul_zero]
    · intro τ ne
      by_contra no
      apply ne
      simp only
      rw [if_neg (by rintro rfl; exact no (linked_self _)), Finset.sum_eq_zero, sub_zero]
      intro μ hμ
      have : C μ τ = 0 := by
        by_contra ne
        have := hC1 μ hμ τ ne
        rw [Finset.mem_erase, hG] at hμ
        exact no (linked_trans hμ.2 this)
      rw [this, mul_zero]
    · have h := h σ
      rw [← Finset.add_sum_erase G _ nG, b1, one_mul] at h
      have h : (ways P (ν - σ) : ℤ) = m ν σ + ∑ μ ∈ G.erase ν, (b μ : ℤ) * m μ σ := by
        exact_mod_cast h
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' F ν, if_pos hν, h]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun μ hμ => by rw [hC2 μ hμ σ, Finset.mul_sum]]
      simp only [mul_assoc]
      ring

end Arche.Lessons.LieStructure.Linked
