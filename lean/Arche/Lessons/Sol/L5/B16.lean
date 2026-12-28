import Mathlib

/-! Solutions of exercises on extensions, representations and characters. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Arche.Lessons.Sol.L5.B16

open Subgroup
open scoped commutatorElement

/-! ## mixed-sheet.20 -/

/-- x.grp.extensions.mixed-sheet.20.solution -/
theorem mixed20 (G : Type*) [Group G] (hG : Nat.card G = 132) (P : Sylow 11 G) :
    (P : Subgroup G).Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hf : (132 : ℕ).factorization 11 = 1 := by
    have h : (132 : ℕ) = 11 ^ 1 * 12 := by norm_num
    rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      (by norm_num : Nat.Prime 11).factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 11 ∣ 12)]
  have hP : Nat.card (P : Subgroup G) = 11 := by
    rw [P.card_eq_multiplicity, hG, hf, pow_one]
  have hidx : (P : Subgroup G).index = 12 := by
    have := (P : Subgroup G).card_mul_index
    rw [hP, hG] at this; omega
  have hdvd : Nat.card (Sylow 11 G) ∣ 12 := hidx ▸ P.card_dvd_index
  have hmod : Nat.card (Sylow 11 G) % 11 = 1 := card_sylow_modEq_one 11 G
  have h12 : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    revert hdvd hmod
    generalize Nat.card (Sylow 11 G) = n at hle ⊢
    interval_cases n <;> omega
  rcases h12 with h | h
  · have : Subsingleton (Sylow 11 G) := (Nat.card_eq_one_iff_unique.mp h).1
    exact P.normal_of_subsingleton
  -- the case of twelve Sylow subgroups is impossible
  have hN : normalizer ((P : Subgroup G) : Set G) = (P : Subgroup G) := by
    have h1 : (normalizer ((P : Subgroup G) : Set G)).index = 12 := by
      exact P.card_eq_index_normalizer.symm.trans h
    have h2 := (normalizer ((P : Subgroup G) : Set G)).card_mul_index
    rw [h1, hG] at h2
    exact (eq_of_le_of_card_ge le_normalizer (by rw [hP]; omega)).symm
  have : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card hP
  have hNC : normalizer ((P : Subgroup G) : Set G) ≤ centralizer ((P : Subgroup G) : Set G) := by
    rw [hN]
    intro x hx
    rw [mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val
      (IsCyclic.commGroup.mul_comm (⟨y, hy⟩ : (P : Subgroup G)) ⟨x, hx⟩)
  set K := (MonoidHom.transferSylow P hNC).ker with hK
  have hKn : K.Normal := by rw [hK]; infer_instance
  have hc : IsComplement' K (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hNC
  have hKc : Nat.card K = 12 := by
    have := hc.card_mul
    rw [hP, hG] at this; omega
  have hfix : ∀ k ∈ K, ∀ y ∈ (P : Subgroup G), y * k = k * y := by
    intro k hk
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hne⟩ := hcon
    have hk1 : k ≠ 1 := by rintro rfl; simp at hne
    -- the map from P to the non-identity elements of K is injective
    have hinj : Function.Injective (fun x : (P : Subgroup G) =>
        (⟨⟨x * k * (x : G)⁻¹, hKn.conj_mem k hk x⟩, by
          simp [Subtype.ext_iff, conj_eq_one_iff, hk1]⟩ : {z : K // z ≠ 1})) := by
      intro a b hab
      have hab' : (a : G) * k * (a : G)⁻¹ = b * k * (b : G)⁻¹ := by
        simpa [Subtype.ext_iff] using hab
      by_contra hne'
      have hz1 : b⁻¹ * a ≠ 1 := fun e => hne' (inv_mul_eq_one.mp e).symm
      have htop : zpowers (b⁻¹ * a) = ⊤ := zpowers_eq_top_of_prime_card hP hz1
      have hzk : Commute (((b⁻¹ * a : (P : Subgroup G))) : G) k := by
        show ((b : G)⁻¹ * a) * k = k * ((b : G)⁻¹ * a)
        have : (b : G)⁻¹ * ((a : G) * k * (a : G)⁻¹) * a = (b : G)⁻¹ * (b * k * (b : G)⁻¹) * a := by
          rw [hab']
        simpa [mul_assoc] using this
      have hy' : (⟨y, hy⟩ : (P : Subgroup G)) ∈ zpowers (b⁻¹ * a) := by rw [htop]; trivial
      obtain ⟨i, hi⟩ := mem_zpowers_iff.mp hy'
      have : y = (((b⁻¹ * a : (P : Subgroup G))) : G) ^ i := by
        have := congrArg Subtype.val hi
        simpa using this.symm
      exact hne (this ▸ (hzk.zpow_left i).eq)
    have hcard : Nat.card {z : K // z ≠ 1} = 11 := by
      have : Fintype K := Fintype.ofFinite _
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, hKc]
    have hbij := (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [hP, hcard]⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [hKc]; norm_num)
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hKc]; norm_num)
    have hord : ∀ z : K, z ≠ 1 → orderOf z = orderOf k := by
      intro z hz
      obtain ⟨x, hx⟩ := hbij.2 ⟨z, hz⟩
      have hx' : (x : G) * k * (x : G)⁻¹ = z := congrArg (fun w => ((w.1 : K) : G)) hx
      rw [← orderOf_coe z, ← hx', ← MulAut.conj_apply, MulEquiv.orderOf_eq]
    have hu1 : u ≠ 1 := by rintro rfl; simp at hu
    have hv1 : v ≠ 1 := by rintro rfl; simp at hv
    have := (hord u hu1).trans (hord v hv1).symm
    rw [hu, hv] at this
    exact absurd this (by norm_num)
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨⟨⟨k, hk⟩, ⟨y, hy⟩⟩, hg⟩ := hc.2 g
  have hg' : k * y = g := hg
  have h1 : y * x * y⁻¹ ∈ (P : Subgroup G) := mul_mem (mul_mem hy hx) (inv_mem hy)
  have h2 := hfix k hk _ h1
  have : g * x * g⁻¹ = y * x * y⁻¹ := by
    have e : g * x * g⁻¹ = k * (y * x * y⁻¹) * k⁻¹ := by rw [← hg']; group
    rw [e, ← h2]; group
  rw [this]; exact h1

/-! ## mixed-sheet.22 -/

/-- x.grp.extensions.mixed-sheet.22.solution -/
theorem mixed22 (G : Type*) [Group G] :
    (commutatorSet G).Finite ↔ Finite (commutator G) := by
  constructor
  · intro h
    have : Finite (commutatorSet G) := h.to_subtype
    infer_instance
  · intro h
    have : (commutator G : Set G).Finite := Set.toFinite _
    refine this.subset ?_
    rintro x ⟨a, b, rfl⟩
    exact commutator_mem_commutator (mem_top a) (mem_top b)

/-! ## representations-and-maschke.02 -/

/-- x.grp.extensions.representations-and-maschke.02.solution -/
theorem maschke02 (G : Type*) [Group G] (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : Representation ℝ G V)
    (inv : ∀ g u v, inner ℝ (ρ g u) (ρ g v) = inner ℝ u v)
    (W : Submodule ℝ V) (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    (∀ u ∈ Wᗮ, ∀ h : G, ∀ w ∈ W,
      inner ℝ (ρ h u) w = inner ℝ u (ρ h⁻¹ w) ∧ inner ℝ u (ρ h⁻¹ w) = 0) ∧
    (∀ u ∈ Wᗮ, ∀ h : G, ρ h u ∈ Wᗮ) := by
  have key : ∀ u ∈ Wᗮ, ∀ h : G, ∀ w ∈ W,
      inner ℝ (ρ h u) w = inner ℝ u (ρ h⁻¹ w) ∧ inner ℝ u (ρ h⁻¹ w) = 0 := by
    intro u hu h w hw
    refine ⟨?_, Submodule.inner_left_of_mem_orthogonal (hW _ _ hw) hu⟩
    have := inv h⁻¹ (ρ h u) w
    rw [ρ.inv_self_apply] at this
    exact this.symm
  refine ⟨key, fun u hu h => ?_⟩
  rw [Submodule.mem_orthogonal']
  intro w hw
  rw [(key u hu h w hw).1, (key u hu h w hw).2]

/-! ## representations-and-maschke.01 -/

section One
variable (F : Type*) [Field F]

def J : Matrix (Fin 2) (Fin 2) F := !![0, -1; 1, 0]

lemma J4 : J F ^ 4 = 1 := by
  have h2 : J F ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show 4 = 2 * 2 from rfl, pow_mul, h2, neg_one_sq]

/-- `c^k ↦ J^k` -/
def rot : Representation F (Multiplicative (ZMod 4)) (Fin 2 → F) where
  toFun c := Matrix.toLin' (J F ^ (Multiplicative.toAdd c).val)
  map_one' := by simp; rfl
  map_mul' a b := by
    have key : ∀ m n : ZMod 4, J F ^ (m + n).val = J F ^ m.val * J F ^ n.val := by
      intro m n
      rw [← pow_add, ZMod.val_add]
      conv_rhs => rw [← Nat.mod_add_div (m.val + n.val) 4, pow_add, pow_mul, J4, one_pow, mul_one]
    rw [toAdd_mul, key, Matrix.toLin'_mul]
    rfl

lemma Japply (v : Fin 2 → F) : (J F).mulVec v = ![-v 1, v 0] := by
  ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rot_gen (v : Fin 2 → F) : rot F (Multiplicative.ofAdd 1) v = ![-v 1, v 0] := by
  have : (1 : ZMod 4).val = 1 := rfl
  show Matrix.toLin' (J F ^ (1 : ZMod 4).val) v = _
  rw [this, pow_one, Matrix.toLin'_apply, Japply]

/-- A submodule is invariant when `J` carries it into itself. -/
lemma inv_iff (L : Submodule F (Fin 2 → F)) :
    (∀ c, ∀ v ∈ L, rot F c v ∈ L) ↔ ∀ v ∈ L, ![-v 1, v 0] ∈ L := by
  constructor
  · intro h v hv
    rw [← rot_gen]; exact h _ v hv
  · intro h c v hv
    have : ∀ n : ℕ, (J F ^ n).mulVec v ∈ L := by
      intro n
      induction n with
      | zero => simpa using hv
      | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, Japply]; exact h _ ih
    exact this _

def line (l : F) : Submodule F (Fin 2 → F) := Submodule.span F {![l, 1]}

lemma line_rank (l : F) : Module.finrank F (line F l) = 1 := by
  refine finrank_span_singleton (fun h => ?_)
  have := congrFun h 1
  simp at this

lemma line_inv (l : F) (hl : l ^ 2 = -1) : ∀ c, ∀ v ∈ line F l, rot F c v ∈ line F l := by
  rw [inv_iff]
  intro v hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
  refine Submodule.mem_span_singleton.mpr ⟨a * l, ?_⟩
  ext i; fin_cases i
  · show a * l * l = -(a * 1)
    linear_combination a * hl
  · show a * l * 1 = a * l
    ring

lemma line_inj : Function.Injective (line F) := by
  intro a b h
  have : ![a, 1] ∈ line F b := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp this
  have h1 := congrFun hc 1
  have h0 := congrFun hc 0
  simp at h1 h0
  rw [h1, one_mul] at h0
  exact h0.symm

lemma line_all (L : Submodule F (Fin 2 → F)) (h1 : Module.finrank F L = 1)
    (hi : ∀ c, ∀ v ∈ L, rot F c v ∈ L) : ∃ l : F, l ^ 2 = -1 ∧ L = line F l := by
  rw [inv_iff] at hi
  obtain ⟨⟨v, hv⟩, hv0, hgen⟩ := finrank_eq_one_iff'.mp h1
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨l, hl⟩ := hgen ⟨_, hi v hv⟩
  have hl' : l • v = ![-v 1, v 0] := congrArg Subtype.val hl
  have e0 : l * v 0 = -v 1 := by simpa using congrFun hl' 0
  have e1 : l * v 1 = v 0 := by simpa using congrFun hl' 1
  have hy : v 1 ≠ 0 := by
    intro h
    apply hv0'
    ext i; fin_cases i
    · show v 0 = 0
      rw [← e1, h, mul_zero]
    · exact h
  have hsq : l ^ 2 = -1 := by
    have : (l ^ 2 + 1) * v 1 = 0 := by linear_combination l * e1 + e0
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hy
  refine ⟨l, hsq, ?_⟩
  have hfr : FiniteDimensional F L := inferInstance
  have hle : line F l ≤ L := by
    rw [line, Submodule.span_singleton_le_iff_mem]
    have : ![l, 1] = (v 1)⁻¹ • v := by
      ext i; fin_cases i
      · show l = (v 1)⁻¹ * v 0
        rw [← e1]; field_simp
      · show 1 = (v 1)⁻¹ * v 1
        rw [inv_mul_cancel₀ hy]
    rw [this]; exact L.smul_mem _ hv
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [line_rank, h1])).symm

/-- The invariant lines correspond to the square roots of `-1`. -/
lemma lines_card : Nat.card {L : Submodule F (Fin 2 → F) //
    Module.finrank F L = 1 ∧ ∀ c, ∀ v ∈ L, rot F c v ∈ L} = Nat.card {l : F // l ^ 2 = -1} := by
  symm
  refine Nat.card_eq_of_bijective (fun l => ⟨line F l.1, line_rank F _, line_inv F _ l.2⟩) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (line_inj F (congrArg Subtype.val h))
  · rintro ⟨L, h1, h2⟩
    obtain ⟨l, hl, e⟩ := line_all F L h1 h2
    exact ⟨⟨l, hl⟩, Subtype.ext e.symm⟩

lemma irr_iff : (rot F).IsIrreducible ↔ ¬ ∃ l : F, l ^ 2 = -1 := by
  constructor
  · rintro h ⟨l, hl⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top
        (⟨line F l, fun c v hv => line_inv F l hl c v hv⟩ : Subrepresentation (rot F)) with e | e
    · have e' : line F l = ⊥ := congrArg Subrepresentation.toSubmodule e
      have := line_rank F l
      rw [e', finrank_bot] at this
      exact zero_ne_one this
    · have e' : line F l = ⊤ := congrArg Subrepresentation.toSubmodule e
      have := line_rank F l
      rw [e', finrank_top, Module.finrank_fin_fun] at this
      omega
  · intro h
    have key : ∀ S : Subrepresentation (rot F), S.toSubmodule = ⊥ ∨ S.toSubmodule = ⊤ := by
      intro S
      have hle := Submodule.finrank_le S.toSubmodule
      rw [Module.finrank_fin_fun] at hle
      have : Module.finrank F S.toSubmodule = 0 ∨ Module.finrank F S.toSubmodule = 1 ∨
          Module.finrank F S.toSubmodule = 2 := by omega
      rcases this with h0 | h1 | h2
      · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
      · obtain ⟨l, hl, _⟩ := line_all F S.toSubmodule h1 (fun c v hv => S.apply_mem_toSubmodule c hv)
        exact absurd ⟨l, hl⟩ h
      · exact Or.inr (Submodule.eq_top_of_finrank_eq (by rw [h2, Module.finrank_fin_fun]))
    have : Nontrivial (Subrepresentation (rot F)) := by
      refine ⟨⊥, ⊤, fun e => ?_⟩
      have : (⊥ : Submodule F (Fin 2 → F)) = ⊤ := congrArg Subrepresentation.toSubmodule e
      exact bot_ne_top this
    refine ⟨fun S => ?_⟩
    rcases key S with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)

end One

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- x.grp.extensions.representations-and-maschke.01.solution -/
theorem maschke01 :
    (∀ (F : Type*) [Field F],
      rot F (Multiplicative.ofAdd 1) = Matrix.toLin' !![0, -1; 1, 0] ∧
      (∀ k : ℕ, rot F (Multiplicative.ofAdd 1 ^ k) = Matrix.toLin' (!![0, -1; 1, 0] ^ k))) ∧
    (∀ (F : Type*) [Field F],
      (∀ L : Submodule F (Fin 2 → F),
        (Module.finrank F L = 1 ∧ ∀ c, ∀ v ∈ L, rot F c v ∈ L) ↔
          ∃ l : F, l ^ 2 = -1 ∧ L = Submodule.span F {![l, 1]}) ∧
      Function.Injective (fun l : F => Submodule.span F {![l, 1]})) ∧
    Nat.card {L : Submodule ℚ (Fin 2 → ℚ) //
      Module.finrank ℚ L = 1 ∧ ∀ c, ∀ v ∈ L, rot ℚ c v ∈ L} = 0 ∧
    Nat.card {L : Submodule ℂ (Fin 2 → ℂ) //
      Module.finrank ℂ L = 1 ∧ ∀ c, ∀ v ∈ L, rot ℂ c v ∈ L} = 2 ∧
    Nat.card {L : Submodule (ZMod 2) (Fin 2 → ZMod 2) //
      Module.finrank (ZMod 2) L = 1 ∧ ∀ c, ∀ v ∈ L, rot (ZMod 2) c v ∈ L} = 1 ∧
    Nat.card {L : Submodule (ZMod 3) (Fin 2 → ZMod 3) //
      Module.finrank (ZMod 3) L = 1 ∧ ∀ c, ∀ v ∈ L, rot (ZMod 3) c v ∈ L} = 0 ∧
    Nat.card {L : Submodule (ZMod 5) (Fin 2 → ZMod 5) //
      Module.finrank (ZMod 5) L = 1 ∧ ∀ c, ∀ v ∈ L, rot (ZMod 5) c v ∈ L} = 2 ∧
    ((rot ℚ).IsIrreducible ∧ ¬ (rot ℂ).IsIrreducible ∧ ¬ (rot (ZMod 2)).IsIrreducible ∧
      (rot (ZMod 3)).IsIrreducible ∧ ¬ (rot (ZMod 5)).IsIrreducible) := by
  have hQ : ¬ ∃ l : ℚ, l ^ 2 = -1 := by
    rintro ⟨l, hl⟩; nlinarith [sq_nonneg l]
  have h3 : ¬ ∃ l : ZMod 3, l ^ 2 = -1 := by decide
  have hC : ∀ l : ℂ, l ^ 2 = -1 ↔ l = Complex.I ∨ l = -Complex.I := by
    intro l
    rw [← Complex.I_sq, sq_eq_sq_iff_eq_or_eq_neg]
  have lines : ∀ (F : Type _) [Field F],
      (∀ L : Submodule F (Fin 2 → F),
        (Module.finrank F L = 1 ∧ ∀ c, ∀ v ∈ L, rot F c v ∈ L) ↔
          ∃ l : F, l ^ 2 = -1 ∧ L = Submodule.span F {![l, 1]}) ∧
      Function.Injective (fun l : F => Submodule.span F {![l, 1]}) := by
    intro F _
    refine ⟨fun L => ⟨fun h => line_all F L h.1 h.2, ?_⟩, line_inj F⟩
    rintro ⟨l, hl, rfl⟩
    exact ⟨line_rank F l, line_inv F l hl⟩
  refine ⟨fun F _ => ⟨?_, fun k => ?_⟩, lines, ?_, ?_, ?_, ?_, ?_, (irr_iff _).mpr hQ, ?_, ?_,
    (irr_iff _).mpr h3, ?_⟩
  · refine LinearMap.ext fun v => ?_
    rw [rot_gen, Matrix.toLin'_apply]; exact (Japply F v).symm
  · rw [map_pow]
    have : rot F (Multiplicative.ofAdd 1) = Matrix.toLin' (J F) := by
      refine LinearMap.ext fun v => ?_
      rw [rot_gen, Matrix.toLin'_apply, Japply]
    rw [this]
    exact (Matrix.toLin'_pow (J F) k).symm
  · rw [lines_card]
    have : IsEmpty {l : ℚ // l ^ 2 = -1} := ⟨fun x => hQ ⟨x.1, x.2⟩⟩
    exact Nat.card_of_isEmpty
  · rw [lines_card]
    have e : {l : ℂ | l ^ 2 = -1} = {Complex.I, -Complex.I} := by
      ext l; simp [hC]
    show Nat.card ↥{l : ℂ | l ^ 2 = -1} = 2
    rw [Nat.card_coe_set_eq, e, Set.ncard_pair]
    intro h
    have := congrArg Complex.im h
    norm_num at this
  · rw [lines_card, Nat.card_eq_fintype_card]; decide
  · rw [lines_card, Nat.card_eq_fintype_card]; decide
  · rw [lines_card, Nat.card_eq_fintype_card]; decide
  · rw [irr_iff]; exact not_not_intro ⟨Complex.I, Complex.I_sq⟩
  · rw [irr_iff]; exact not_not_intro (by decide)
  · rw [irr_iff]; exact not_not_intro (by decide)

/-! ## mixed-sheet.21 -/

/-- x.grp.extensions.mixed-sheet.21.solution -/
theorem mixed21 (G : Type*) [Group G] [Fintype G] (F : Type*) [Field F]
    (hn : (Fintype.card G : F) ≠ 0) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (W : Submodule F V) (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ (ρbar : Representation F G (V ⧸ W)) (ρA : Representation F G ((V ⧸ W) →ₗ[F] W)),
      (∀ g, W.mkQ ∘ₗ ρ g = ρbar g ∘ₗ W.mkQ) ∧
      -- (a)
      (∀ g T u, ((ρA g T) u : V) = ρ g (T (ρbar g⁻¹ u))) ∧
      Function.Bijective (fun T : (V ⧸ W) →ₗ[F] W => Fintype.card G • T) ∧
      (∃ s : (V ⧸ W) →ₗ[F] V, W.mkQ ∘ₗ s = LinearMap.id) ∧
      ∀ s : (V ⧸ W) →ₗ[F] V, W.mkQ ∘ₗ s = LinearMap.id →
        -- (b)
        (∃ d : G → ((V ⧸ W) →ₗ[F] W),
          (∀ g, W.subtype ∘ₗ d g = ρ g ∘ₗ s ∘ₗ ρbar g⁻¹ - s) ∧
          (∀ g h, d (g * h) = d g + ρA g (d h)) ∧
          ((∀ g, d g = 0) ↔ ∀ g, ρ g ∘ₗ s = s ∘ₗ ρbar g)) ∧
        -- (d): `id - s q` is the projection onto `W` with kernel `s(U)`
        ((∀ v, ((LinearMap.id : V →ₗ[F] V) - s ∘ₗ W.mkQ) v ∈ W) ∧
          (∀ w ∈ W, ((LinearMap.id : V →ₗ[F] V) - s ∘ₗ W.mkQ) w = w) ∧
          LinearMap.ker (LinearMap.id - s ∘ₗ W.mkQ) = LinearMap.range s) ∧
        -- (c) and (d)
        (∃ s' : (V ⧸ W) →ₗ[F] V,
          s' = (Fintype.card G : F)⁻¹ • ∑ y : G, ρ y ∘ₗ s ∘ₗ ρbar y⁻¹ ∧
          W.mkQ ∘ₗ s' = LinearMap.id ∧
          (∀ g, ρ g ∘ₗ s' = s' ∘ₗ ρbar g) ∧
          (∀ g, ∀ v ∈ LinearMap.range s', ρ g v ∈ LinearMap.range s') ∧
          IsCompl W (LinearMap.range s') ∧
          (Fintype.card G : F)⁻¹ • ∑ y : G, ρ y ∘ₗ (LinearMap.id - s ∘ₗ W.mkQ) ∘ₗ ρ y⁻¹
            = LinearMap.id - s' ∘ₗ W.mkQ ∧
          (∀ v, ((LinearMap.id : V →ₗ[F] V) - s' ∘ₗ W.mkQ) v ∈ W) ∧
          (∀ w ∈ W, ((LinearMap.id : V →ₗ[F] V) - s' ∘ₗ W.mkQ) w = w) ∧
          LinearMap.ker (LinearMap.id - s' ∘ₗ W.mkQ) = LinearMap.range s') := by
  let ρbar : Representation F G (V ⧸ W) :=
    { toFun := fun g => W.mapQ W (ρ g) (hW g)
      map_one' := by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        simp
      map_mul' := fun a b => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        simp }
  let ρW : Representation F G W :=
    { toFun := fun g => (ρ g).restrict (hW g)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hq : ∀ g v, W.mkQ (ρ g v) = ρbar g (W.mkQ v) := fun g v => rfl
  have hbb : ∀ g u, ρbar g (ρbar g⁻¹ u) = u := fun g u => ρbar.self_inv_apply g u
  have hbb' : ∀ g u, ρbar g⁻¹ (ρbar g u) = u := fun g u => ρbar.inv_self_apply g u
  have hker : ∀ v, W.mkQ v = 0 ↔ v ∈ W := fun v => Submodule.Quotient.mk_eq_zero W
  refine ⟨ρbar, ρbar.linHom ρW, fun g => rfl, fun g T u => rfl, ?_, ?_, ?_⟩
  · have e : (fun T : (V ⧸ W) →ₗ[F] W => Fintype.card G • T)
        = fun T => (Fintype.card G : F) • T := by
      funext T; rw [Nat.cast_smul_eq_nsmul]
    rw [e]
    exact ⟨fun a b h => (smul_right_inj hn).mp h,
      fun T => ⟨(Fintype.card G : F)⁻¹ • T, smul_inv_smul₀ hn T⟩⟩
  · exact W.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ W)
  intro s hs
  have hs' : ∀ u, W.mkQ (s u) = u := fun u => LinearMap.congr_fun hs u
  have hmem : ∀ g u, ρ g (s (ρbar g⁻¹ u)) - s u ∈ W := by
    intro g u
    rw [← hker, map_sub, hq, hs', hs', hbb, sub_self]
  have proj : (∀ v, ((LinearMap.id : V →ₗ[F] V) - s ∘ₗ W.mkQ) v ∈ W) ∧
      (∀ w ∈ W, ((LinearMap.id : V →ₗ[F] V) - s ∘ₗ W.mkQ) w = w) ∧
      LinearMap.ker (LinearMap.id - s ∘ₗ W.mkQ) = LinearMap.range s := by
    refine ⟨fun v => ?_, fun w hw => ?_, ?_⟩
    · rw [← hker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs', LinearMap.id_apply,
        sub_self]
    · rw [LinearMap.sub_apply, LinearMap.comp_apply, (hker w).mpr hw, map_zero, sub_zero,
        LinearMap.id_apply]
    · ext v
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        sub_eq_zero]
      constructor
      · intro h; exact ⟨_, h.symm⟩
      · rintro ⟨u, rfl⟩; rw [hs']
  refine ⟨?_, proj, ?_⟩
  · refine ⟨fun g => LinearMap.codRestrict W (ρ g ∘ₗ s ∘ₗ ρbar g⁻¹ - s) (fun u => hmem g u),
      fun g => rfl, fun g h => ?_, ?_⟩
    swap
    · have z : ∀ g, LinearMap.codRestrict W (ρ g ∘ₗ s ∘ₗ ρbar g⁻¹ - s) (fun u => hmem g u) = 0 ↔
          ρ g ∘ₗ s = s ∘ₗ ρbar g := by
        intro g
        constructor
        · intro h
          refine LinearMap.ext fun u => ?_
          have := congrArg Subtype.val (LinearMap.congr_fun h (ρbar g u))
          change ρ g (s (ρbar g⁻¹ (ρbar g u))) - s (ρbar g u) = 0 at this
          rw [hbb', sub_eq_zero] at this
          exact this
        · intro h
          refine LinearMap.ext fun u => Subtype.ext ?_
          change ρ g (s (ρbar g⁻¹ u)) - s u = 0
          have := LinearMap.congr_fun h (ρbar g⁻¹ u)
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hbb] at this
          rw [this, sub_self]
      exact forall_congr' z
    refine LinearMap.ext fun u => Subtype.ext ?_
    show ρ (g * h) (s (ρbar (g * h)⁻¹ u)) - s u =
      (ρ g (s (ρbar g⁻¹ u)) - s u) + ρ g (ρ h (s (ρbar h⁻¹ (ρbar g⁻¹ u))) - s (ρbar g⁻¹ u))
    rw [mul_inv_rev, map_mul, map_mul, map_sub]
    simp only [Module.End.mul_apply]
    abel
  set s' := (Fintype.card G : F)⁻¹ • ∑ y : G, ρ y ∘ₗ s ∘ₗ ρbar y⁻¹ with hs'def
  have s'app : ∀ u, s' u = (Fintype.card G : F)⁻¹ • ∑ y : G, ρ y (s (ρbar y⁻¹ u)) := by
    intro u
    rw [hs'def, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have avg : ∀ x : V, (Fintype.card G : F)⁻¹ • ∑ _y : G, x = x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ hn]
  have qs' : ∀ u, W.mkQ (s' u) = u := by
    intro u
    rw [s'app, map_smul, map_sum]
    have : ∀ y : G, W.mkQ (ρ y (s (ρbar y⁻¹ u))) = u := fun y => by rw [hq, hs', hbb]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F, inv_smul_smul₀ hn]
  have comm : ∀ g u, ρ g (s' u) = s' (ρbar g u) := by
    intro g u
    rw [s'app, s'app, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply, hbb']
  have hcompl : IsCompl W (LinearMap.range s') := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro v hv ⟨u, rfl⟩
      have : u = 0 := by rw [← qs' u, hker]; exact hv
      rw [this, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      refine Submodule.mem_sup.mpr ⟨v - s' (W.mkQ v), ?_, s' (W.mkQ v), ⟨_, rfl⟩, sub_add_cancel _ _⟩
      rw [← hker, map_sub, qs', sub_self]
  refine ⟨s', rfl, LinearMap.ext qs', fun g => LinearMap.ext (comm g), ?_, hcompl, ?_, ?_, ?_, ?_⟩
  · rintro g v ⟨u, rfl⟩
    exact ⟨ρbar g u, (comm g u).symm⟩
  · refine LinearMap.ext fun v => ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    have : ∀ y : G, (ρ y ∘ₗ (LinearMap.id - s ∘ₗ W.mkQ) ∘ₗ ρ y⁻¹) v
        = v - ρ y (s (ρbar y⁻¹ (W.mkQ v))) := by
      intro y
      show ρ y (ρ y⁻¹ v - s (W.mkQ (ρ y⁻¹ v))) = _
      rw [map_sub, ρ.self_inv_apply, hq]
    simp_rw [this]
    rw [Finset.sum_sub_distrib, smul_sub, avg]
    show _ = v - s' (W.mkQ v)
    rw [s'app]
  · intro v
    show v - s' (W.mkQ v) ∈ W
    rw [← hker, map_sub, qs', sub_self]
  · intro w hw
    show w - s' (W.mkQ w) = w
    rw [(hker w).mpr hw, map_zero, sub_zero]
  · ext v
    rw [LinearMap.mem_ker]
    show v - s' (W.mkQ v) = 0 ↔ _
    constructor
    · intro h
      exact ⟨W.mkQ v, (sub_eq_zero.mp h).symm⟩
    · rintro ⟨u, rfl⟩
      rw [qs', sub_self]

/-! ## mixed-sheet.18 -/

section Eighteen

/-- `a^k b^j` -/
def F20 := ZMod 5 × ZMod 4

instance : DecidableEq F20 := inferInstanceAs (DecidableEq (ZMod 5 × ZMod 4))
instance : Fintype F20 := inferInstanceAs (Fintype (ZMod 5 × ZMod 4))
instance : Mul F20 := ⟨fun x y => (x.1 + 2 ^ x.2.val * y.1, x.2 + y.2)⟩
instance : One F20 := ⟨((0 : ZMod 5), (0 : ZMod 4))⟩
instance : Inv F20 := ⟨fun x => (-(2 ^ (-x.2).val * x.1), -x.2)⟩

instance : Group F20 :=
  Group.ofLeftAxioms
    (show ∀ a b c : F20, a * b * c = a * (b * c) by decide +kernel)
    (show ∀ a : F20, 1 * a = a by decide)
    (show ∀ a : F20, a⁻¹ * a = 1 by decide)

def fa : F20 := ((1 : ZMod 5), (0 : ZMod 4))
def fb : F20 := ((0 : ZMod 5), (1 : ZMod 4))

def cls (g : F20) : Fin 5 :=
  if g.2 = 0 then (if g.1 = 0 then 0 else 1) else (if g.2 = 1 then 2 else if g.2 = 2 then 3 else 4)

def reps : Fin 5 → F20 := ![1, fa, fb, fb ^ 2, fb ^ 3]

/-- act on the points of `F_5` -/
def act (g : F20) (x : ZMod 5) : ZMod 5 := 2 ^ g.2.val * x + g.1

def M (g : F20) : Matrix (Fin 4) (Fin 4) ℤ := fun x y =>
  (if act g ((y.val : ZMod 5) + 1) = (x.val : ZMod 5) + 1 then 1 else 0)
    - (if act g 0 = (x.val : ZMod 5) + 1 then 1 else 0)

lemma M_one : M 1 = 1 := by decide +kernel

lemma M_mul : ∀ g h : F20, M (g * h) = M g * M h := by decide +kernel

def Z : Fin 5 → ℤ := ![4, -1, 0, 0, 0]

lemma M_trace : ∀ g : F20, ∑ i, M g i i = Z (cls g) := by decide +kernel

def table : Fin 5 → Fin 5 → ℂ :=
  ![![1, 1, 1, 1, 1], ![1, 1, Complex.I, -1, -Complex.I], ![1, 1, -1, 1, -1],
    ![1, 1, -Complex.I, -1, Complex.I], ![4, -1, 0, 0, 0]]

def lin (m : ℕ) : F20 →* ℂ where
  toFun g := Complex.I ^ (m * g.2.val)
  map_one' := by
    have : (1 : F20).2.val = 0 := rfl
    simp [this]
  map_mul' g h := by
    have e : (g * h).2.val = (g.2.val + h.2.val) % 4 := ZMod.val_add g.2 h.2
    have I4 : ∀ n : ℕ, Complex.I ^ (m * (n % 4)) = Complex.I ^ (m * n) := by
      intro n
      conv_rhs => rw [← Nat.mod_add_div n 4, mul_add, pow_add, mul_left_comm, pow_mul _ 4,
        Complex.I_pow_four, one_pow, mul_one]
    rw [e, I4, mul_add, pow_add]

def lrep (m : ℕ) : Representation ℂ F20 ℂ where
  toFun g := lin m g • LinearMap.id
  map_one' := by rw [map_one, one_smul]; rfl
  map_mul' a b := by
    refine LinearMap.ext fun v => ?_
    simp [mul_assoc, mul_left_comm]

lemma lrep_char (m : ℕ) (g : F20) : (lrep m).character g = lin m g := by
  show LinearMap.trace ℂ ℂ (lin m g • LinearMap.id) = _
  simp

def Mc (g : F20) : Matrix (Fin 4) (Fin 4) ℂ := (M g).map (Int.castRingHom ℂ)

def prep : Representation ℂ F20 (Fin 4 → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (Mc g)
  map_one' := by
    have : Mc 1 = 1 := by
      rw [Mc, M_one]; exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [this, map_one]
  map_mul' a b := by
    have : Mc (a * b) = Mc a * Mc b := by
      rw [Mc, M_mul]; exact Matrix.map_mul
    rw [this, map_mul]

lemma prep_char (g : F20) : prep.character g = (Z (cls g) : ℂ) := by
  show LinearMap.trace ℂ _ (Matrix.toLin' (Mc g)) = _
  rw [Matrix.trace_toLin'_eq, ← M_trace]
  simp [Mc, Matrix.trace]

/-- A representation whose character has norm one is irreducible. -/
lemma irr_of_norm {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V)
    (h : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = 1) :
    ρ.IsIrreducible := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hc
  have h1 : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    have := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
    rw [h] at this
    exact_mod_cast this.symm
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    have : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top this
  refine ⟨fun S => ?_⟩
  by_cases hS : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hS)
  refine Or.inr (Subrepresentation.toSubmodule_injective ?_)
  show S.toSubmodule = ⊤
  obtain ⟨p, hp⟩ := S.toSubmodule.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  set q : V →ₗ[ℂ] V := S.toSubmodule.subtype ∘ₗ p with hq
  have qmem : ∀ v, q v ∈ S.toSubmodule := fun v => (p v).2
  have qfix : ∀ v ∈ S.toSubmodule, q v = v := fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun hp ⟨v, hv⟩)
  set P : V →ₗ[ℂ] V := (Nat.card G : ℂ)⁻¹ • ∑ g : G, ρ g ∘ₗ q ∘ₗ ρ g⁻¹ with hP
  have Papp : ∀ v, P v = (Nat.card G : ℂ)⁻¹ • ∑ g : G, ρ g (q (ρ g⁻¹ v)) := by
    intro v
    rw [hP, LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have Pcomm : ∀ a v, P (ρ a v) = ρ a (P v) := by
    intro a v
    rw [Papp, Papp, map_smul, map_sum]
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply, ρ.inv_self_apply]
  have Pfix : ∀ v ∈ S.toSubmodule, P v = v := by
    intro v hv
    have : ∀ g : G, ρ g (q (ρ g⁻¹ v)) = v := by
      intro g
      rw [qfix _ (S.apply_mem_toSubmodule g⁻¹ hv), ρ.self_inv_apply]
    rw [Papp]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  have Pmem : ∀ v, P v ∈ S.toSubmodule := by
    intro v
    rw [Papp]
    exact S.toSubmodule.smul_mem _ (S.toSubmodule.sum_mem fun g _ =>
      S.apply_mem_toSubmodule g (qmem _))
  let Pi : Representation.IntertwiningMap ρ ρ :=
    ⟨P, fun g => LinearMap.ext fun v => Pcomm g v⟩
  let I1 : Representation.IntertwiningMap ρ ρ := ⟨LinearMap.id, fun g => rfl⟩
  have I1ne : I1 ≠ 0 := by
    intro e
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (congrArg (fun f : Representation.IntertwiningMap ρ ρ => f.toLinearMap x) e)
  obtain ⟨c, hc'⟩ := (finrank_eq_one_iff_of_nonzero' I1 I1ne).mp h1 Pi
  have hPc : ∀ v, P v = c • v := fun v =>
    (congrArg (fun f : Representation.IntertwiningMap ρ ρ => f.toLinearMap v) hc').symm
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hS
  have c1 : c = 1 := by
    have : c • v = (1 : ℂ) • v := by rw [one_smul, ← hPc, Pfix v hv]
    exact smul_left_injective ℂ hv0 this
  rw [eq_top_iff]
  intro w _
  have := Pmem w
  rwa [hPc, c1, one_smul] at this

lemma sum_cls (f : Fin 5 → ℂ) : ∑ g : F20, f (cls g) =
    f 0 + 4 * f 1 + 5 * f 2 + 5 * f 3 + 5 * f 4 := by
  have h : ∀ c : Fin 5, (Finset.univ.filter fun g => cls g = c).card = (![1, 4, 5, 5, 5] : Fin 5 → ℕ) c := by
    decide
  rw [← Finset.sum_fiberwise' Finset.univ cls f, Fin.sum_univ_five]
  simp only [Finset.sum_const, h]
  simp

lemma cls_inv : ∀ g : F20, cls g⁻¹ = (![0, 1, 4, 3, 2] : Fin 5 → Fin 5) (cls g) := by decide

lemma card20 : Nat.card F20 = 20 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma norm_one (i : Fin 5) : (Nat.card F20 : ℂ)⁻¹ *
    ∑ g : F20, table i (cls g) * table i (cls g⁻¹) = 1 := by
  simp_rw [cls_inv]
  rw [sum_cls (fun c => table i c * table i ((![0, 1, 4, 3, 2] : Fin 5 → Fin 5) c)), card20]
  fin_cases i <;> simp [table, Complex.I_mul_I] <;> norm_num

lemma table_lin (m : Fin 4) (g : F20) : lin m.val g = table m.castSucc (cls g) := by
  obtain ⟨k, j⟩ := g
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, I2]; ring
  have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have I6 : Complex.I ^ 6 = -1 := by rw [show 6 = 4 + 2 from rfl, pow_add, I4, I2, one_mul]
  have I9 : Complex.I ^ 9 = Complex.I := by
    rw [show 9 = 4 * 2 + 1 from rfl, pow_add, pow_mul, I4]; simp
  show Complex.I ^ (m.val * j.val) = table m.castSucc (cls (k, j))
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    revert j; decide
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  rcases hj with rfl | rfl | rfl | rfl
  · have : cls (k, 0) = 0 ∨ cls (k, 0) = 1 := by
      unfold cls; simp only [if_true]; split <;> simp
    rcases this with h | h <;> rw [h] <;> fin_cases m <;> simp [table]
  · rw [show cls (k, 1) = 2 from rfl, v1]; fin_cases m <;> simp [table, I2, I3]
  · rw [show cls (k, 2) = 3 from rfl, v2]; fin_cases m <;> simp [table, I2, I4, I6]
  · rw [show cls (k, 3) = 4 from rfl, v3]; fin_cases m <;> simp [table, I3, I6, I9]

lemma table_four (g : F20) : (Z (cls g) : ℂ) = table 4 (cls g) := by
  generalize cls g = c
  fin_cases c <;> simp [Z, table]

lemma lrep_irr (m : Fin 4) : (lrep m.val).IsIrreducible := by
  apply irr_of_norm
  simp only [lrep_char, table_lin]
  exact norm_one _

lemma prep_irr : prep.IsIrreducible := by
  apply irr_of_norm
  simp only [prep_char, table_four]
  exact norm_one _

lemma cls_reps : ∀ c, cls (reps c) = c := by decide

/-- Every irreducible character is a row of the table. -/
lemma complete (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ F20 W) [σ.IsIrreducible] (conj : ∀ g h : F20, cls g = cls h → IsConj g h) :
    ∃ i : Fin 5, ∀ g, σ.character g = table i (cls g) := by
  have hc : (Nat.card F20 : ℂ) ≠ 0 := by rw [card20]; norm_num
  have : Invertible (Nat.card F20 : ℂ) := invertibleOfNonzero hc
  set f : Fin 5 → ℂ := fun c => σ.character (reps c) with hf
  have hσ : ∀ g, σ.character g = f (cls g) := by
    intro g
    obtain ⟨c, hcg⟩ := isConj_iff.mp (conj (reps (cls g)) g (cls_reps _))
    rw [← hcg, Representation.char_conj]
    rw [hcg]
  by_contra hcon
  push Not at hcon
  have orth : ∀ i : Fin 5, ∑ g : F20, f (cls g) * table i (cls g⁻¹) = 0 := by
    intro i
    have key : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (τ : Representation ℂ F20 U) [τ.IsIrreducible],
        (∀ g, τ.character g = table i (cls g)) →
        ∑ g : F20, f (cls g) * table i (cls g⁻¹) = 0 := by
      intro U _ _ _ τ _ hτ
      have h := Representation.char_orthonormal σ τ
      rw [if_neg] at h
      · have h' := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hc)
        simpa only [hσ, hτ] using h'
      · rintro ⟨e⟩
        obtain ⟨g, hg⟩ := hcon i
        exact hg ((congrFun (Representation.char_iso e) g).symm.trans (hτ g))
    induction i using Fin.lastCases with
    | last =>
      have := prep_irr
      exact key (Fin 4 → ℂ) prep (fun g => by rw [prep_char]; exact table_four g)
    | cast m =>
      have := lrep_irr m
      exact key ℂ (lrep m.val) (fun g => by rw [lrep_char]; exact table_lin m g)
  have eqs : ∀ i : Fin 5, f 0 * table i 0 + 4 * (f 1 * table i 1) + 5 * (f 2 * table i 4)
      + 5 * (f 3 * table i 3) + 5 * (f 4 * table i 2) = 0 := by
    intro i
    have h := orth i
    simp_rw [cls_inv] at h
    rw [sum_cls (fun c => f c * table i ((![0, 1, 4, 3, 2] : Fin 5 → Fin 5) c))] at h
    simpa using h
  have e0 := eqs 0
  have e1 := eqs 1
  have e2 := eqs 2
  have e3 := eqs 3
  have e4 := eqs 4
  simp [table] at e0 e1 e2 e3 e4
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have z0 : f 0 = 0 := by linear_combination (1/20 : ℂ) * (e0 + e1 + e2 + e3) + (1/5 : ℂ) * e4
  have z1 : f 1 = 0 := by linear_combination (1/20 : ℂ) * (e0 + e1 + e2 + e3) - (1/20 : ℂ) * e4
  have z3 : f 3 = 0 := by linear_combination (1/20 : ℂ) * (e0 - e1 + e2 - e3)
  have s24 : f 4 + f 2 = 0 := by linear_combination (1/10 : ℂ) * (e0 - e2)
  have d24 : (f 4 - f 2) * Complex.I = 0 := by linear_combination (1/10 : ℂ) * (e1 - e3)
  have d' : f 4 - f 2 = 0 := (mul_eq_zero.mp d24).resolve_right Complex.I_ne_zero
  have z4 : f 4 = 0 := by linear_combination (1/2 : ℂ) * (s24 + d')
  have z2 : f 2 = 0 := by linear_combination (1/2 : ℂ) * (s24 - d')
  have fz : ∀ c, f c = 0 := by
    intro c; fin_cases c
    exacts [z0, z1, z2, z3, z4]
  have h := Representation.char_orthonormal σ σ
  rw [if_pos ⟨Representation.Equiv.refl σ⟩] at h
  simp [hσ, fz] at h

end Eighteen

/-- x.grp.extensions.mixed-sheet.18.solution -/
theorem mixed18 :
    Nat.card F20 = 20 ∧ fa ^ 5 = 1 ∧ fb ^ 4 = 1 ∧ fb * fa * fb⁻¹ = fa ^ 2 ∧
    closure {fa, fb} = ⊤ ∧
    (∀ g h : F20, IsConj g h ↔ cls g = cls h) ∧
    (∀ c, cls (reps c) = c) ∧ reps = ![1, fa, fb, fb ^ 2, fb ^ 3] ∧
    (∀ c, Nat.card {g : F20 // cls g = c} = (![1, 4, 5, 5, 5] : Fin 5 → ℕ) c) ∧
    table = ![![1, 1, 1, 1, 1], ![1, 1, Complex.I, -1, -Complex.I], ![1, 1, -1, 1, -1],
      ![1, 1, -Complex.I, -1, Complex.I], ![4, -1, 0, 0, 0]] ∧
    (∀ i : Fin 4, ∃ ρ : Representation ℂ F20 ℂ, ρ.IsIrreducible ∧
      ∀ g, ρ.character g = table i.castSucc (cls g)) ∧
    (∃ ψ : Representation ℂ F20 (Fin 4 → ℂ), ψ.IsIrreducible ∧
      (∀ g, ψ.character g = table 4 (cls g)) ∧
      (∀ g, ψ.character g = (Nat.card {x : ZMod 5 // act g x = x} : ℂ) - 1)) ∧
    (∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ F20 W), σ.IsIrreducible →
        ∃ i : Fin 5, ∀ g, σ.character g = table i (cls g)) ∧
    Function.Injective table := by
  have conj : ∀ g h : F20, IsConj g h ↔ cls g = cls h := by
    simp only [isConj_iff]; decide +kernel
  refine ⟨card20, by decide, by decide, by decide, ?_, conj, cls_reps, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    have hg : ∀ g : F20, ∃ i : Fin 5, ∃ j : Fin 4, g = fa ^ i.val * fb ^ j.val := by decide +kernel
    obtain ⟨i, j, rfl⟩ := hg g
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
  · intro c
    rw [Nat.card_eq_fintype_card]
    revert c; decide
  · intro i
    exact ⟨lrep i.val, lrep_irr i, fun g => by rw [lrep_char]; exact table_lin i g⟩
  · refine ⟨prep, prep_irr, fun g => by rw [prep_char]; exact table_four g, fun g => ?_⟩
    have h : ∀ g : F20, Z (cls g) = (Fintype.card {x : ZMod 5 // act g x = x} : ℤ) - 1 := by
      decide +kernel
    rw [prep_char, h, Nat.card_eq_fintype_card]
    push_cast; ring
  · intro W _ _ _ σ hσ
    exact complete W σ (fun g h e => (conj g h).mpr e)
  · intro i j h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    have hI : Complex.I ≠ 1 := fun e => by simpa using congrArg Complex.im e
    have hI' : Complex.I ≠ -1 := fun e => by simpa using congrArg Complex.im e
    have hI0 : Complex.I ≠ -Complex.I := fun e => by
      have := congrArg Complex.im e; norm_num at this
    have n1 : (-1 : ℂ) ≠ 1 := by norm_num
    have n4 : (4 : ℂ) ≠ 1 := by norm_num
    have nI1 : -Complex.I ≠ 1 := fun e => by simpa using congrArg Complex.im e
    have nI2 : -Complex.I ≠ -1 := fun e => by simpa using congrArg Complex.im e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (simp [table, hI, hI', hI0, n1, n4, nI1, nI2, hI.symm, hI'.symm, hI0.symm, n1.symm,
          n4.symm, nI1.symm, nI2.symm, Complex.I_ne_zero] at h0 h2)

/-! ## mixed-sheet.19 -/

section Nineteen

abbrev C := Multiplicative (ZMod 2)
abbrev S3 := Equiv.Perm (Fin 3)

/-- A central extension of `C₂` by `S₃`. -/
def IsExt {G : Type*} [Group G] (ι : C →* G) (π : G →* S3) : Prop :=
  Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker ∧ ι.range ≤ center G

/-- Equivalence of extensions. -/
def Eqv {G H : Type*} [Group G] [Group H] (ι : C →* G) (π : G →* S3) (ι' : C →* H) (π' : H →* S3) :
    Prop := ∃ θ : G ≃* H, (∀ z, θ (ι z) = ι' z) ∧ ∀ g, π' (θ g) = π g

def Splits {G : Type*} [Group G] (π : G →* S3) : Prop := ∃ s : S3 →* G, ∀ x, π (s x) = x

lemma Eqv.symm {G H : Type*} [Group G] [Group H] {ι : C →* G} {π : G →* S3} {ι' : C →* H}
    {π' : H →* S3} (h : Eqv ι π ι' π') : Eqv ι' π' ι π := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨θ.symm, fun z => ?_, fun g => ?_⟩
  · rw [← h1, θ.symm_apply_apply]
  · rw [← h2, θ.apply_symm_apply]

lemma Eqv.trans {G H K : Type*} [Group G] [Group H] [Group K] {ι : C →* G} {π : G →* S3}
    {ι' : C →* H} {π' : H →* S3} {ι'' : C →* K} {π'' : K →* S3}
    (h : Eqv ι π ι' π') (h' : Eqv ι' π' ι'' π'') : Eqv ι π ι'' π'' := by
  obtain ⟨θ, h1, h2⟩ := h
  obtain ⟨θ', h1', h2'⟩ := h'
  exact ⟨θ.trans θ', fun z => by simp [h1, h1'], fun g => by simp [h2, h2']⟩

lemma Eqv.splits {G H : Type*} [Group G] [Group H] {ι : C →* G} {π : G →* S3} {ι' : C →* H}
    {π' : H →* S3} (h : Eqv ι π ι' π') (s : Splits π) : Splits π' := by
  obtain ⟨θ, _, h2⟩ := h
  obtain ⟨s, hs⟩ := s
  exact ⟨θ.toMonoidHom.comp s, fun x => (h2 _).trans (hs x)⟩

lemma C_cases (z : C) : z = 1 ∨ z = Multiplicative.ofAdd 1 := by revert z; decide

lemma card_ext {G : Type*} [Group G] {ι : C →* G} {π : G →* S3} (h : IsExt ι π) :
    Nat.card G = 12 := by
  obtain ⟨hi, hs, he, _⟩ := h
  have h1 := π.ker.card_mul_index
  rw [index_ker, MonoidHom.range_eq_top.mpr hs, card_top, ← he,
    ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv] at h1
  have a : Nat.card C = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have b : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [a, b] at h1
  exact h1.symm

/-- A morphism of extensions is an equivalence. -/
lemma eqv_of_hom {G H : Type*} [Group G] [Group H] {ι : C →* G} {π : G →* S3} {ι' : C →* H}
    {π' : H →* S3} (hE : IsExt ι π) (hE' : IsExt ι' π') (θ : G →* H)
    (h1 : θ (ι (Multiplicative.ofAdd 1)) = ι' (Multiplicative.ofAdd 1))
    (h2 : ∀ g, π' (θ g) = π g) : Eqv ι π ι' π' := by
  have h1' : ∀ z, θ (ι z) = ι' z := by
    intro z
    rcases C_cases z with rfl | rfl
    · simp
    · exact h1
  have inj : Function.Injective θ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have : x ∈ ι.range := by
      rw [hE.2.2.1, MonoidHom.mem_ker, ← h2, hx, map_one]
    obtain ⟨y, rfl⟩ := this
    rw [h1'] at hx
    rw [hE'.1 (hx.trans (map_one ι').symm), map_one]
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [card_ext hE']; norm_num)
  have bij := (Nat.bijective_iff_injective_and_card θ).mpr ⟨inj, by rw [card_ext hE, card_ext hE']⟩
  exact ⟨MulEquiv.ofBijective θ bij, h1', h2⟩

def c3 : S3 := finRotate 3
def t2 : S3 := Equiv.swap 0 1

def πD : DihedralGroup 6 →* S3 where
  toFun
    | .r i => c3 ^ i.val
    | .sr i => t2 * c3 ^ i.val
  map_one' := by decide
  map_mul' := by decide

def ιD : C →* DihedralGroup 6 where
  toFun z := .r (3 * ((Multiplicative.toAdd z).val : ZMod 6))
  map_one' := by decide
  map_mul' := by decide

def πQ : QuaternionGroup 3 →* S3 where
  toFun
    | .a i => c3 ^ i.val
    | .xa i => t2 * c3 ^ i.val
  map_one' := by decide
  map_mul' := by decide

def ιQ : C →* QuaternionGroup 3 where
  toFun z := .a (3 * ((Multiplicative.toAdd z).val : ZMod 6))
  map_one' := by decide
  map_mul' := by decide

def ιP : C →* C × S3 := MonoidHom.inl C S3
def πP : C × S3 →* S3 := MonoidHom.snd C S3

lemma extD : IsExt ιD πD := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x; decide
  · rintro x ⟨z, rfl⟩
    rw [mem_center_iff]
    revert z; decide

lemma extQ : IsExt ιQ πQ := by
  refine ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide, ?_, ?_⟩
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x; decide
  · rintro x ⟨z, rfl⟩
    rw [mem_center_iff]
    revert z; decide

lemma extP : IsExt ιP πP := by
  refine ⟨fun a b h => congrArg Prod.fst h, fun x => ⟨(1, x), rfl⟩, ?_, ?_⟩
  · ext ⟨a, b⟩
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨z, hz⟩; exact (congrArg Prod.snd hz).symm
    · intro h
      exact ⟨a, Prod.ext rfl (by exact h.symm)⟩
  · rintro x ⟨z, rfl⟩
    rw [mem_center_iff]
    rintro ⟨a, b⟩
    exact Prod.ext (mul_comm a z) (by simp [ιP])

lemma nonsplitQ : ¬ Splits πQ := by
  rintro ⟨s, hs⟩
  have h : ∀ x : QuaternionGroup 3, x ^ 2 = 1 → πQ x = 1 := by decide
  have h2 : s t2 ^ 2 = 1 := by
    rw [← map_pow, show t2 ^ 2 = 1 by decide, map_one]
  have := h _ h2
  rw [hs] at this
  exact absurd this (by decide)

lemma splitP : Splits πP := ⟨MonoidHom.inr C S3, fun _ => rfl⟩

lemma classify {G : Type*} [Group G] {ι : C →* G} {π : G →* S3} (h : IsExt ι π) :
    Eqv ιD πD ι π ∨ Eqv ιQ πQ ι π := by
  have hE := h
  obtain ⟨hi, hs, he, hc⟩ := h
  set z := ι (Multiplicative.ofAdd 1) with hz
  have z2 : z ^ 2 = 1 := by
    rw [hz, ← map_pow, show (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 by decide, map_one]
  have z1 : z ≠ 1 := by
    intro e
    have := hi (e.trans (map_one ι).symm)
    exact absurd this (by decide)
  have zc : ∀ g : G, Commute z g := fun g =>
    (mem_center_iff.mp (hc ⟨_, rfl⟩) g).symm
  have πz : π z = 1 := by
    have : z ∈ π.ker := he ▸ ⟨_, rfl⟩
    exact this
  have ker : ∀ k, π k = 1 → k = 1 ∨ k = z := by
    intro k hk
    have : k ∈ ι.range := by rw [he]; exact hk
    obtain ⟨y, rfl⟩ := this
    rcases C_cases y with rfl | rfl
    · simp
    · exact Or.inr rfl
  have ker2 : ∀ k, π k = 1 → k ^ 2 = 1 := by
    intro k hk
    rcases ker k hk with rfl | rfl
    · simp
    · exact z2
  obtain ⟨w0, hw0⟩ := hs c3
  obtain ⟨u, hu⟩ := hs t2
  set w := w0 ^ 4 with hw
  have πw : π w = c3 := by rw [hw, map_pow, hw0]; decide
  have w3 : w ^ 3 = 1 := by
    have : (w0 ^ 3) ^ 2 = 1 := ker2 _ (by rw [map_pow, hw0]; decide)
    rw [hw, ← pow_mul, show 4 * 3 = (3 * 2) * 2 from rfl, pow_mul, pow_mul, this, one_pow]
  have uw : u * w * u⁻¹ = w⁻¹ := by
    have hk : π (u * w * u⁻¹ * w) = 1 := by
      simp only [map_mul, map_inv, hu, πw]; decide
    have cube : (u * w * u⁻¹) ^ 3 = 1 := by rw [conj_pow, w3]; group
    rcases ker _ hk with e | e
    · exact eq_inv_of_mul_eq_one_left e
    · exfalso
      have e' : u * w * u⁻¹ = z * w⁻¹ := by rw [← e]; group
      rw [e', (zc w⁻¹).mul_pow, inv_pow, w3, inv_one, mul_one, pow_succ, z2, one_mul] at cube
      exact z1 cube
  set A := w * z with hA
  have πA : π A = c3 := by rw [hA, map_mul, πw, πz, mul_one]
  have A3 : A ^ 3 = z := by
    rw [hA, ((zc w).symm).mul_pow, w3, one_mul, pow_succ, z2, one_mul]
  have A6 : A ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, A3, z2]
  have uA : u * A * u⁻¹ = A⁻¹ := by
    have zz : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact z2)
    have uz : u * z * u⁻¹ = z := by rw [← (zc u).eq]; group
    have : u * A * u⁻¹ = (u * w * u⁻¹) * (u * z * u⁻¹) := by rw [hA]; group
    rw [this, uw, uz, hA, mul_inv_rev, zz]
    exact (zc w⁻¹).symm.eq
  let e : ZMod 6 → G := fun i => A ^ i.val
  have eadd : ∀ i j : ZMod 6, e (i + j) = e i * e j := by
    intro i j
    show A ^ (i + j).val = A ^ i.val * A ^ j.val
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) 6, pow_add, pow_mul, A6, one_pow, mul_one]
  have e0 : e 0 = 1 := by
    show A ^ (0 : ZMod 6).val = 1
    rw [ZMod.val_zero, pow_zero]
  have eneg : ∀ i, e (-i) = (e i)⁻¹ := by
    intro i
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← eadd, neg_add_cancel, e0]
  have eu : ∀ i, e i * u = u * e (-i) := by
    intro i
    have h1 : u * e i * u⁻¹ = (e i)⁻¹ := by
      show u * A ^ i.val * u⁻¹ = (A ^ i.val)⁻¹
      rw [← conj_pow, uA, inv_pow]
    have h2 : u * e (-i) * u⁻¹ = e i := by
      rw [eneg, show u * (e i)⁻¹ * u⁻¹ = (u * e i * u⁻¹)⁻¹ by group, h1, inv_inv]
    conv_lhs => rw [← h2]
    group
  have πe : ∀ i : ZMod 6, π (e i) = c3 ^ i.val := fun i => by
    show π (A ^ i.val) = _
    rw [map_pow, πA]
  have e3 : e 3 = z := A3
  have m1 : ∀ i j, e i * (u * e j) = u * e (j - i) := by
    intro i j
    rw [← mul_assoc, eu, mul_assoc, ← eadd, neg_add_eq_sub]
  have m2 : ∀ i j, u * e i * e j = u * e (i + j) := by
    intro i j; rw [mul_assoc, ← eadd]
  have m3 : ∀ i j, u * e i * (u * e j) = u ^ 2 * e (j - i) := by
    intro i j
    rw [mul_assoc, m1, ← mul_assoc, ← pow_two]
  have u2 : u ^ 2 = 1 ∨ u ^ 2 = z := ker _ (by rw [map_pow, hu]; decide)
  rcases u2 with u2 | u2
  · left
    let θ : DihedralGroup 6 →* G := MonoidHom.mk' (fun x => match x with
        | .r i => e i
        | .sr i => u * e i) (by
      rintro (i | i) (j | j)
      · exact eadd i j
      · exact (m1 i j).symm
      · exact (m2 i j).symm
      · show e (j - i) = u * e i * (u * e j)
        rw [m3, u2, one_mul])
    refine eqv_of_hom extD hE θ ?_ ?_
    · show e 3 = z
      exact e3
    · rintro (i | i)
      · exact πe i
      · show π (u * e i) = t2 * c3 ^ i.val
        rw [map_mul, hu, πe]
  · right
    let θ : QuaternionGroup 3 →* G := MonoidHom.mk' (fun x => match x with
        | .a i => e i
        | .xa i => u * e i) (by
      rintro (i | i) (j | j)
      · exact eadd i j
      · exact (m1 i j).symm
      · exact (m2 i j).symm
      · show e ((3 : ZMod 6) + j - i) = u * e i * (u * e j)
        rw [m3, u2, ← e3, ← eadd, add_sub_assoc])
    refine eqv_of_hom extQ hE θ ?_ ?_
    · show e 3 = z
      exact e3
    · rintro (i | i)
      · exact πe i
      · show π (u * e i) = t2 * c3 ^ i.val
        rw [map_mul, hu, πe]

lemma notPQ : ¬ Eqv ιP πP ιQ πQ := fun h => nonsplitQ (h.splits splitP)

lemma eqvDP : Eqv ιD πD ιP πP :=
  (classify extP).resolve_right (fun h => notPQ h.symm)

/-! ### `H²` -/

def Coc (f : S3 → S3 → ZMod 2) : Prop := ∀ g h k, f h k + f g (h * k) = f g h + f (g * h) k

def Cob (f : S3 → S3 → ZMod 2) : Prop := ∃ φ : S3 → ZMod 2, ∀ g h, f g h = φ g + φ h - φ (g * h)

/-- the middle group of a cocycle -/
def Ef (f : S3 → S3 → ZMod 2) (_ : Coc f) := ZMod 2 × S3

section
variable (f : S3 → S3 → ZMod 2) (hf : Coc f)
include hf

lemma f1l (k : S3) : f 1 k = f 1 1 := by
  have := hf 1 1 k
  simp only [one_mul] at this
  exact add_right_cancel this

lemma f1r (g : S3) : f g 1 = f 1 1 := by
  have := hf g 1 1
  simp only [mul_one] at this
  exact (add_right_cancel this).symm

instance : Mul (Ef f hf) := ⟨fun x y => (x.1 + y.1 + f x.2 y.2, x.2 * y.2)⟩
instance : One (Ef f hf) := ⟨(-(f 1 1), (1 : S3))⟩
instance : Inv (Ef f hf) := ⟨fun x => (-x.1 - f x.2⁻¹ x.2 - f 1 1, x.2⁻¹)⟩

instance : Group (Ef f hf) := Group.ofLeftAxioms
  (fun x y z => Prod.ext (by
      show (x.1 + y.1 + f x.2 y.2) + z.1 + f (x.2 * y.2) z.2
        = x.1 + (y.1 + z.1 + f y.2 z.2) + f x.2 (y.2 * z.2)
      linear_combination -(hf x.2 y.2 z.2)) (mul_assoc _ _ _))
  (fun x => Prod.ext (by
      show -(f 1 1) + x.1 + f 1 x.2 = x.1
      rw [f1l f hf x.2]; ring) (one_mul _))
  (fun x => Prod.ext (by
      show (-x.1 - f x.2⁻¹ x.2 - f 1 1) + x.1 + f x.2⁻¹ x.2 = -(f 1 1)
      ring) (inv_mul_cancel x.2))

def ιf : C →* Ef f hf := MonoidHom.mk' (fun z => (Multiplicative.toAdd z - f 1 1, (1 : S3)))
  (fun a b => Prod.ext (by
    show Multiplicative.toAdd (a * b) - f 1 1
      = (Multiplicative.toAdd a - f 1 1) + (Multiplicative.toAdd b - f 1 1) + f 1 1
    rw [toAdd_mul]; ring) (one_mul _).symm)

def πf : Ef f hf →* S3 := MonoidHom.mk' (fun x => x.2) (fun _ _ => rfl)

lemma ιf_mul (a : C) (x : Ef f hf) : ιf f hf a * x = (Multiplicative.toAdd a + x.1, x.2) := by
  refine Prod.ext ?_ (one_mul _)
  show Multiplicative.toAdd a - f 1 1 + x.1 + f 1 x.2 = _
  rw [f1l f hf x.2]; ring

lemma extf : IsExt (ιf f hf) (πf f hf) := by
  refine ⟨fun a b h => ?_, fun x => ⟨(0, x), rfl⟩, ?_, ?_⟩
  · have := congrArg Prod.fst h
    exact Multiplicative.toAdd.injective (sub_left_injective this)
  · ext x
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩; rfl
    · intro h
      refine ⟨Multiplicative.ofAdd (x.1 + f 1 1), Prod.ext ?_ (Eq.symm h)⟩
      show x.1 + f 1 1 - f 1 1 = x.1
      ring
  · rintro x ⟨z, rfl⟩
    rw [mem_center_iff]
    intro y
    refine Prod.ext ?_ (show y.2 * 1 = 1 * y.2 by rw [mul_one, one_mul])
    show y.1 + (Multiplicative.toAdd z - f 1 1) + f y.2 1
      = (Multiplicative.toAdd z - f 1 1) + y.1 + f 1 y.2
    rw [f1l f hf y.2, f1r f hf y.2]; ring

end

lemma h2 : ∃ f0, Coc f0 ∧ ¬ Cob f0 ∧ ∀ f, Coc f → Cob f ∨ Cob (f - f0) := by
  choose σ hσ using extQ.2.1
  have hk : ∀ g h, ∃ y : C, ιQ y = σ g * σ h * (σ (g * h))⁻¹ := by
    intro g h
    have : σ g * σ h * (σ (g * h))⁻¹ ∈ ιQ.range := by
      rw [extQ.2.2.1, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, hσ, mul_inv_cancel]
    exact this
  choose y hy using hk
  let f0 : S3 → S3 → ZMod 2 := fun g h => Multiplicative.toAdd (y g h)
  have mul : ∀ g h, σ g * σ h = ιQ (Multiplicative.ofAdd (f0 g h)) * σ (g * h) := by
    intro g h
    show _ = ιQ (y g h) * _
    rw [hy]; group
  have cen : ∀ a x, x * ιQ a = ιQ a * x := fun a x =>
    mem_center_iff.mp (extQ.2.2.2 ⟨a, rfl⟩) x
  have coc : Coc f0 := by
    intro g h k
    have L : σ g * σ h * σ k
        = ιQ (Multiplicative.ofAdd (f0 g h + f0 (g * h) k)) * σ (g * h * k) := by
      rw [mul, mul_assoc, mul, ← mul_assoc, ← map_mul, ofAdd_add]
    have R : σ g * (σ h * σ k)
        = ιQ (Multiplicative.ofAdd (f0 h k + f0 g (h * k))) * σ (g * (h * k)) := by
      rw [mul h k, ← mul_assoc, cen, mul_assoc, mul, ← mul_assoc, ← map_mul, ofAdd_add]
    rw [mul_assoc (σ g), R, mul_assoc g h k] at L
    exact Multiplicative.ofAdd.injective (extQ.1 (mul_right_cancel L))
  refine ⟨f0, coc, ?_, fun f hf => ?_⟩
  · rintro ⟨φ, hφ⟩
    apply nonsplitQ
    refine ⟨MonoidHom.mk' (fun g => ιQ (Multiplicative.ofAdd (-φ g)) * σ g) (fun g h => ?_),
      fun g => ?_⟩
    · have : ιQ (Multiplicative.ofAdd (-φ g)) * σ g * (ιQ (Multiplicative.ofAdd (-φ h)) * σ h)
          = ιQ (Multiplicative.ofAdd (-φ g) * Multiplicative.ofAdd (-φ h)
              * Multiplicative.ofAdd (f0 g h)) * σ (g * h) := by
        rw [mul_assoc, ← mul_assoc (σ g), cen, mul_assoc, mul, map_mul, map_mul]
        group
      rw [this, ← ofAdd_add, ← ofAdd_add]
      congr 3
      rw [hφ]; ring
    · show πQ (ιQ _ * σ g) = g
      have : ∀ a, πQ (ιQ a) = 1 := fun a => by
        have : ιQ a ∈ πQ.ker := extQ.2.2.1 ▸ ⟨a, rfl⟩
        exact this
      rw [map_mul, this, one_mul, hσ]
  · rcases classify (extf f hf) with h | h
    · left
      obtain ⟨θ, _, h2⟩ := eqvDP.symm.trans h
      let s : S3 → Ef f hf := fun g => θ (1, g)
      have s2 : ∀ g, (s g).2 = g := fun g => h2 (1, g)
      have smul : ∀ g h, s g * s h = s (g * h) := by
        intro g h
        show θ (1, g) * θ (1, h) = θ (1, g * h)
        rw [← map_mul, Prod.mk_mul_mk, one_mul]
      refine ⟨fun g => -(s g).1, fun g h => ?_⟩
      have := congrArg Prod.fst (smul g h)
      change (s g).1 + (s h).1 + f (s g).2 (s h).2 = (s (g * h)).1 at this
      rw [s2, s2] at this
      linear_combination this
    · right
      obtain ⟨θ, h1, h2⟩ := h
      let s : S3 → Ef f hf := fun g => θ (σ g)
      have s2 : ∀ g, (s g).2 = g := fun g => (h2 (σ g)).trans (hσ g)
      have smul : ∀ g h, s g * s h = ιf f hf (Multiplicative.ofAdd (f0 g h)) * s (g * h) := by
        intro g h
        show θ (σ g) * θ (σ h) = _ * θ (σ (g * h))
        rw [← map_mul, mul, map_mul, h1]
      refine ⟨fun g => -(s g).1, fun g h => ?_⟩
      have := congrArg Prod.fst (smul g h)
      rw [ιf_mul] at this
      change (s g).1 + (s h).1 + f (s g).2 (s h).2 = f0 g h + (s (g * h)).1 at this
      rw [s2, s2] at this
      show f g h - f0 g h = _
      linear_combination this

end Nineteen

/-- x.grp.extensions.mixed-sheet.19.solution -/
theorem mixed19 :
    -- the two classes, inequivalent
    IsExt ιP πP ∧ IsExt ιQ πQ ∧ ¬ Eqv ιP πP ιQ πQ ∧
    (∀ (G : Type*) [Group G] (ι : C →* G) (π : G →* S3), IsExt ι π →
      Eqv ι π ιP πP ∨ Eqv ι π ιQ πQ) ∧
    -- splitting and middle groups
    Splits πP ∧ ¬ Splits πQ ∧ Nonempty (C × S3 ≃* DihedralGroup 6) ∧
    -- `H²(S₃, C₂)` has order two
    (∃ f0, Coc f0 ∧ ¬ Cob f0 ∧ ∀ f, Coc f → Cob f ∨ Cob (f - f0)) := by
  refine ⟨extP, extQ, notPQ, fun G _ ι π h => ?_, splitP, nonsplitQ, ?_, h2⟩
  · rcases classify h with h | h
    · exact Or.inl (h.symm.trans eqvDP)
    · exact Or.inr h.symm
  · obtain ⟨θ, _⟩ := eqvDP
    exact ⟨θ.symm⟩

/-! ## mixed-sheet.23 -/

section TwentyThree

/-- `N_G(H) = C_G(H)` -/
def NC {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  normalizer (H : Set G) = centralizer (H : Set G)

lemma NC_iff {G : Type*} [Group G] [Finite G] (H : Subgroup G) [IsMulCommutative H] :
    NC H ↔ ∀ n : G, (∀ x, x ∈ H ↔ n * x * n⁻¹ ∈ H) → ∀ x ∈ H, x * n = n * x := by
  have cn : centralizer (H : Set G) ≤ normalizer (H : Set G) := by
    intro c hc
    rw [mem_centralizer_iff] at hc
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      rw [← hc x hx, mul_inv_cancel_right]; exact hx
    · intro hx
      have h1 := hc _ hx
      have h2 : c * x = c * (c * x * c⁻¹) := by
        calc c * x = (c * x * c⁻¹) * c := by group
          _ = c * (c * x * c⁻¹) := h1
      exact (congrArg (· ∈ H) (mul_left_cancel h2)).mpr hx
  unfold NC
  constructor
  · intro h n hn x hx
    have : n ∈ centralizer (H : Set G) := h ▸ mem_normalizer_iff.mpr hn
    exact mem_centralizer_iff.mp this x hx
  · intro h
    refine le_antisymm (fun n hn => ?_) cn
    rw [mem_centralizer_iff]
    exact h n (mem_normalizer_iff.mp hn)

lemma NC_map {G H : Type*} [Group G] [Group H] [Finite G] (f : G ≃* H) (K : Subgroup G)
    [IsMulCommutative K] (h : NC K) : NC (K.map f.toMonoidHom) := by
  have : Finite H := Finite.of_equiv G f.toEquiv
  have mem : ∀ y, y ∈ K.map f.toMonoidHom ↔ f.symm y ∈ K := fun y => mem_map_equiv
  have : IsMulCommutative (K.map f.toMonoidHom) := by
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have := congrArg Subtype.val (mul_comm' (⟨_, (mem a).mp a.2⟩ : K) ⟨_, (mem b).mp b.2⟩)
    apply f.symm.injective
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]; exact this
  rw [NC_iff] at h ⊢
  intro n hn x hx
  have := h (f.symm n) (fun y => by
    have := hn (f y)
    rw [mem, mem] at this
    simpa using this) (f.symm x) ((mem x).mp hx)
  apply f.symm.injective
  simpa using this

lemma sylow_conj {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P0 : Subgroup G)
    (h0 : Nat.card P0 = p ^ (Nat.card G).factorization p) (P : Sylow p G) :
    ∃ g : G, (P : Subgroup G) = P0.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (Sylow.ofCard P0 h0) P
  refine ⟨g, ?_⟩
  rw [← hg]
  rfl

lemma fact_of {p a m n : ℕ} (hp : p.Prime) (h : n = p ^ a * m) (hm : ¬ p ∣ m) :
    n.factorization p = a := by
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  rw [h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0]
  simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hm]

def ofF {G : Type*} [Group G] (T : Finset G) (h1 : (1 : G) ∈ T) (hm : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T)
    (hi : ∀ a ∈ T, a⁻¹ ∈ T) : Subgroup G :=
  { carrier := T, one_mem' := h1, mul_mem' := fun ha hb => hm _ ha _ hb, inv_mem' := hi _ }

section Concrete
variable {G : Type*} [Group G] [Finite G] [DecidableEq G] [Fintype G]

/-- every Sylow subgroup is central in its normaliser, with the given normal complement -/
lemma yes {p a m : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m)
    (T : Finset G) (h1 : (1 : G) ∈ T) (hmul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) (hi : ∀ a ∈ T, a⁻¹ ∈ T)
    (hT : T.card = p ^ a) (com : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (nc : ∀ n : G, (∀ x ∈ T, n * x * n⁻¹ ∈ T) → ∀ x ∈ T, x * n = n * x)
    (K : Finset G) (k1 : (1 : G) ∈ K) (kmul : ∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) (ki : ∀ a ∈ K, a⁻¹ ∈ K)
    (kn : ∀ x ∈ K, ∀ g : G, g * x * g⁻¹ ∈ K) (kc : K.card = m) (P : Sylow p G) :
    NC (P : Subgroup G) ∧ (ofF K k1 kmul ki).Normal ∧
      IsComplement' (ofF K k1 kmul ki) (P : Subgroup G) := by
  have hp : p.Prime := Fact.out
  set H := ofF T h1 hmul hi with hH
  have cH : Nat.card H = p ^ a := by
    rw [← hT]; exact Nat.card_eq_finsetCard T
  have cK : Nat.card (ofF K k1 kmul ki) = m := by
    rw [← kc]; exact Nat.card_eq_finsetCard K
  obtain ⟨g, hg⟩ := sylow_conj H (by rw [cH, fact_of hp hG hm]) P
  have : IsMulCommutative H :=
    ⟨⟨fun x y => Subtype.ext (com x.1 x.2 y.1 y.2)⟩⟩
  have ncH : NC H := (NC_iff H).mpr fun n hn => nc n fun x hx => (hn x).mp hx
  have hK : (ofF K k1 kmul ki).Normal := ⟨fun x hx g => kn x hx g⟩
  refine ⟨by rw [hg]; exact NC_map _ _ ncH, hK, ?_⟩
  have cP : Nat.card (P : Subgroup G) = p ^ a := by
    rw [P.card_eq_multiplicity, fact_of hp hG hm]
  refine isComplement'_of_coprime (by rw [cK, cP, hG, mul_comm]) ?_
  rw [cK, cP]
  exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hm).symm)

/-- no Sylow subgroup is central in its normaliser; they are normal -/
lemma no {p a m : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m)
    (T : Finset G) (h1 : (1 : G) ∈ T) (hmul : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) (hi : ∀ a ∈ T, a⁻¹ ∈ T)
    (hT : T.card = p ^ a) (com : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (nor : ∀ x ∈ T, ∀ g : G, g * x * g⁻¹ ∈ T)
    (bad : ∃ n : G, ∃ x ∈ T, x * n ≠ n * x) (P : Sylow p G) :
    ¬ NC (P : Subgroup G) ∧ (P : Subgroup G).Normal := by
  have hp : p.Prime := Fact.out
  set H := ofF T h1 hmul hi with hH
  have cH : Nat.card H = p ^ a := by
    rw [← hT]; exact Nat.card_eq_finsetCard T
  have hn : H.Normal := ⟨fun x hx g => nor x hx g⟩
  obtain ⟨g, hg⟩ := sylow_conj H (by rw [cH, fact_of hp hG hm]) P
  have e : (P : Subgroup G) = H := by
    rw [hg]
    refine eq_of_le_of_card_ge ?_ ?_
    · rintro x ⟨y, hy, rfl⟩
      exact hn.conj_mem y hy g
    · rw [← hg, P.card_eq_multiplicity, fact_of hp hG hm, cH]
  refine ⟨?_, e ▸ hn⟩
  rw [e]
  intro h
  have : IsMulCommutative H :=
    ⟨⟨fun x y => Subtype.ext (com x.1 x.2 y.1 y.2)⟩⟩
  obtain ⟨n, x, hx, hne⟩ := bad
  refine hne ((NC_iff H).mp h n (fun y => ?_) x hx)
  exact (mem_normalizer_iff.mp (by rw [normalizer_eq_top]; trivial)) y

end Concrete

abbrev A4 := alternatingGroup (Fin 4)

lemma cardA4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

def V4 : Finset A4 := Finset.univ.filter fun x => x * x = 1
def T3 : Finset A4 :=
  {1, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    (⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ : A4) ^ 2}

lemma two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
lemma three_prime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
attribute [local instance] two_prime three_prime

lemma A4_two (P : Sylow 2 A4) : ¬ NC (P : Subgroup A4) ∧ (P : Subgroup A4).Normal :=
  no (a := 2) (m := 3) (by rw [cardA4]; norm_num) (by norm_num) V4
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P

lemma A4_three (P : Sylow 3 A4) : NC (P : Subgroup A4) ∧
    ∃ K : Subgroup A4, K.Normal ∧ (∀ x, x ∈ K ↔ x * x = 1) ∧ IsComplement' K (P : Subgroup A4) := by
  have := yes (a := 1) (m := 4) (p := 3) (G := A4) (by rw [cardA4]; norm_num) (by norm_num) T3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) V4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) P
  refine ⟨this.1, _, this.2.1, fun x => ?_, this.2.2⟩
  show x ∈ V4 ↔ _
  simp [V4]

open DihedralGroup in
def D6two : Finset (DihedralGroup 6) := {r 0, r 3, sr 0, sr 3}
open DihedralGroup in
def D6three : Finset (DihedralGroup 6) := {r 0, r 2, r 4}

lemma D6_two (P : Sylow 2 (DihedralGroup 6)) : NC (P : Subgroup (DihedralGroup 6)) ∧
    ∃ K : Subgroup (DihedralGroup 6), K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ D6three) ∧
      IsComplement' K (P : Subgroup (DihedralGroup 6)) := by
  have := yes (a := 2) (m := 3) (p := 2) (G := DihedralGroup 6)
    (by rw [DihedralGroup.nat_card]; norm_num) (by norm_num) D6two
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) D6three (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) P
  exact ⟨this.1, _, this.2.1, fun x => Iff.rfl, this.2.2⟩

lemma D6_three (P : Sylow 3 (DihedralGroup 6)) :
    ¬ NC (P : Subgroup (DihedralGroup 6)) ∧ (P : Subgroup (DihedralGroup 6)).Normal :=
  no (a := 1) (m := 4) (by rw [DihedralGroup.nat_card]; norm_num) (by norm_num) D6three
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P

open QuaternionGroup in
def Q3two : Finset (QuaternionGroup 3) := {a 0, a 3, xa 0, xa 3}
open QuaternionGroup in
def Q3three : Finset (QuaternionGroup 3) := {a 0, a 2, a 4}

lemma cardQ3 : Nat.card (QuaternionGroup 3) = 12 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma Q3_two (P : Sylow 2 (QuaternionGroup 3)) : NC (P : Subgroup (QuaternionGroup 3)) ∧
    ∃ K : Subgroup (QuaternionGroup 3), K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ Q3three) ∧
      IsComplement' K (P : Subgroup (QuaternionGroup 3)) := by
  have := yes (a := 2) (m := 3) (p := 2) (G := QuaternionGroup 3)
    (by rw [cardQ3]; norm_num) (by norm_num) Q3two
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) Q3three (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) P
  exact ⟨this.1, _, this.2.1, fun x => Iff.rfl, this.2.2⟩

lemma Q3_three (P : Sylow 3 (QuaternionGroup 3)) :
    ¬ NC (P : Subgroup (QuaternionGroup 3)) ∧ (P : Subgroup (QuaternionGroup 3)).Normal :=
  no (a := 1) (m := 4) (by rw [cardQ3]; norm_num) (by norm_num) Q3three
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P

def F5 : Finset F20 := Finset.univ.filter fun x => x.2 = (0 : ZMod 4)
def F4 : Finset F20 := {1, fb, fb ^ 2, fb ^ 3}

lemma F20_two (P : Sylow 2 F20) : NC (P : Subgroup F20) ∧
    ∃ K : Subgroup F20, K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ F5) ∧ IsComplement' K (P : Subgroup F20) := by
  have := yes (a := 2) (m := 5) (p := 2) (G := F20)
    (by rw [card20]; norm_num) (by norm_num) F4
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) F5 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) P
  exact ⟨this.1, _, this.2.1, fun x => Iff.rfl, this.2.2⟩

lemma F20_five (P : Sylow 5 F20) : ¬ NC (P : Subgroup F20) ∧ (P : Subgroup F20).Normal :=
  no (a := 1) (m := 4) (by rw [card20]; norm_num) (by norm_num) F5
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P

open DihedralGroup in
def D9two : Finset (DihedralGroup 9) := {r 0, sr 0}
open DihedralGroup in
def D9three : Finset (DihedralGroup 9) := {r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8}

lemma D9_two (P : Sylow 2 (DihedralGroup 9)) : NC (P : Subgroup (DihedralGroup 9)) ∧
    ∃ K : Subgroup (DihedralGroup 9), K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ D9three) ∧
      IsComplement' K (P : Subgroup (DihedralGroup 9)) := by
  have := yes (a := 1) (m := 9) (p := 2) (G := DihedralGroup 9)
    (by rw [DihedralGroup.nat_card]; norm_num) (by norm_num) D9two
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) D9three (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) P
  exact ⟨this.1, _, this.2.1, fun x => Iff.rfl, this.2.2⟩

lemma D9_three (P : Sylow 3 (DihedralGroup 9)) :
    ¬ NC (P : Subgroup (DihedralGroup 9)) ∧ (P : Subgroup (DihedralGroup 9)).Normal :=
  no (a := 2) (m := 2) (by rw [DihedralGroup.nat_card]; norm_num) (by norm_num) D9three
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) P

/-- the key step: a prime `m > l` acting on a group of order `l` or `l²` -/
lemma aut_order {R : Type*} [Group R] [Finite R] {l m a : ℕ} (hl : l.Prime) (hm : m.Prime)
    (lm : l < m) (ha : a ≤ 2) (cR : Nat.card R = l ^ a) (σ : MulAut R) (hσ : orderOf σ = m) :
    l = 2 ∧ m = 3 ∧ a = 2 := by
  have : Fact m.Prime := ⟨hm⟩
  have σ1 : σ ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hσ
    exact hm.one_lt.ne hσ
  have hpg : IsPGroup m (zpowers σ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hσ, pow_one])
  let F : Subgroup R :=
    { carrier := {x | σ x = x}
      one_mem' := map_one σ
      mul_mem' := fun {x y} (hx : σ x = x) (hy : σ y = y) => by
        show σ (x * y) = x * y
        rw [map_mul, hx, hy]
      inv_mem' := fun {x} (hx : σ x = x) => by
        show σ x⁻¹ = x⁻¹
        rw [map_inv, hx] }
  have fp : MulAction.fixedPoints (zpowers σ) R = (F : Set R) := by
    ext x
    constructor
    · intro h
      exact h ⟨σ, mem_zpowers σ⟩
    · rintro (h : σ x = x) ⟨τ, hτ⟩
      have : zpowers σ ≤ MulAction.stabilizer (MulAut R) x := zpowers_le.mpr h
      exact this hτ
  have mod := hpg.card_modEq_card_fixedPoints R
  rw [fp] at mod
  have mod' : Nat.card R ≡ Nat.card F [MOD m] := mod
  obtain ⟨b, hb, cF⟩ := (Nat.dvd_prime_pow hl).mp (cR ▸ F.card_subgroup_dvd_card)
  have ba : b < a := by
    refine lt_of_le_of_ne hb (fun e => σ1 ?_)
    have : F = ⊤ := eq_top_of_card_eq F (by rw [cF, cR, e])
    ext x
    have hx : x ∈ F := this ▸ mem_top x
    exact hx
  rw [cR, cF] at mod'
  have d : m ∣ l ^ a - l ^ b :=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right hl.pos hb)).mp mod'.symm
  have e : l ^ a - l ^ b = l ^ b * (l ^ (a - b) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hb]
  rw [e] at d
  have d' : m ∣ l ^ (a - b) - 1 := by
    rcases hm.dvd_mul.mp d with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hm hl).mp (hm.dvd_of_dvd_pow h)
      omega
    · exact h
  have l2 := hl.two_le
  have k : a - b = 1 ∨ a - b = 2 := by omega
  rcases k with k | k
  · rw [k, pow_one] at d'
    have := Nat.le_of_dvd (by omega) d'
    omega
  · rw [k] at d'
    have f : l ^ 2 - 1 = (l + 1) * (l - 1) := by simpa using Nat.sq_sub_sq l 1
    rw [f] at d'
    have m1 : m ∣ l + 1 := by
      rcases hm.dvd_mul.mp d' with h | h
      · exact h
      · have := Nat.le_of_dvd (by omega) h
        omega
    have := Nat.le_of_dvd (by omega) m1
    have m3 : m = l + 1 := by omega
    have l_eq : l = 2 := by
      rcases hl.eq_two_or_odd with h | h
      · exact h
      · rcases hm.eq_two_or_odd with h' | h' <;> omega
    omega

lemma part_c {G : Type*} [Group G] {l m a b : ℕ} (hl : l.Prime) (hm : m.Prime) (lm : l < m)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 3) (hG : Nat.card G = l ^ a * m ^ b)
    (R : Sylow l G) (bad : ¬ NC (R : Subgroup G)) : Nonempty (G ≃* A4) := by
  have : Fact l.Prime := ⟨hl⟩
  have : Fact m.Prime := ⟨hm⟩
  have : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact (Nat.mul_pos (pow_pos hl.pos _) (pow_pos hm.pos _)).ne')
  have lm' : ¬ l ∣ m ^ b := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hl hm).mp (hl.dvd_of_dvd_pow h)
    omega
  have cR : Nat.card (R : Subgroup G) = l ^ a := by
    rw [R.card_eq_multiplicity, fact_of hl hG lm']
  have iR : (R : Subgroup G).index = m ^ b := by
    have := (R : Subgroup G).card_mul_index
    rw [cR, hG] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos _) this
  have comm : IsMulCommutative (R : Subgroup G) := by
    have : a = 1 ∨ a = 2 := by omega
    rcases this with h | h
    · have : IsCyclic (R : Subgroup G) := isCyclic_of_prime_card (by rw [cR, h, pow_one])
      exact ⟨⟨fun x y => IsCyclic.commGroup.mul_comm x y⟩⟩
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := l) (by rw [cR, h])
  set N := normalizer ((R : Subgroup G) : Set G) with hN
  set C := centralizer ((R : Subgroup G) : Set G) with hC
  have RC : (R : Subgroup G) ≤ C := le_centralizer (R : Subgroup G)
  have RN : (R : Subgroup G) ≤ N := le_normalizer
  have CN : C ≤ N := by
    intro c hc
    rw [hC, mem_centralizer_iff] at hc
    rw [hN, mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      rw [← hc x hx, mul_inv_cancel_right]; exact hx
    · intro hx
      have h1 := hc _ hx
      have h2 : c * x = c * (c * x * c⁻¹) := by
        calc c * x = (c * x * c⁻¹) * c := by group
          _ = c * (c * x * c⁻¹) := h1
      rw [← mul_left_cancel h2] at hx; exact hx
  set φ := (R : Subgroup G).normalizerMonoidHom with hφ
  have cr : Nat.card φ.range = C.relIndex N := by
    rw [← index_ker, hφ, normalizerMonoidHom_ker]
    rfl
  have d1 : C.relIndex N ∣ (R : Subgroup G).relIndex N := relIndex_dvd_of_le_left N RC
  have d2 : (R : Subgroup G).relIndex N ∣ m ^ b := iR ▸ relIndex_dvd_index_of_le RN
  have ne1 : C.relIndex N ≠ 1 := fun h =>
    bad (le_antisymm (relIndex_eq_one.mp h) CN)
  have md : m ∣ C.relIndex N := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hm).mp (d1.trans d2)
    rw [hk]
    refine dvd_pow_self m (fun e => ne1 ?_)
    rw [hk, e, pow_zero]
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := φ.range) m (cr ▸ md)
  have ha2 : a ≤ 2 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := aut_order (R := (R : Subgroup G)) hl hm lm ha2 cR σ.1
    (by rw [orderOf_coe, hσ])
  have b1 : b = 1 := by omega
  subst b1
  have G12 : Nat.card G = 12 := by rw [hG]; norm_num
  have r3 : (R : Subgroup G).relIndex N = 3 :=
    Nat.dvd_antisymm (by simpa using d2) (md.trans d1)
  have Ntop : N = ⊤ := by
    have := relIndex_mul_index RN
    rw [r3, iR, pow_one] at this
    exact index_eq_one.mp (by omega)
  have Rn : (R : Subgroup G).Normal := normalizer_eq_top_iff.mp Ntop
  have c3' : ∀ S : Sylow 3 G, Nat.card (S : Subgroup G) = 3 := by
    intro S
    rw [S.card_eq_multiplicity, fact_of Nat.prime_three (a := 1) (m := 4)
      (by rw [G12]; norm_num) (by norm_num), pow_one]
  have i3 : ∀ S : Sylow 3 G, (S : Subgroup G).index = 4 := by
    intro S
    have := (S : Subgroup G).card_mul_index
    rw [c3', G12] at this; omega
  obtain ⟨S⟩ : Nonempty (Sylow 3 G) := inferInstance
  have n4 : Nat.card (Sylow 3 G) = 4 := by
    have hdvd : Nat.card (Sylow 3 G) ∣ 4 := i3 S ▸ S.card_dvd_index
    have hmod : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
    have ne : Nat.card (Sylow 3 G) ≠ 1 := by
      intro h
      have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.mp h).1
      have Sn : (S : Subgroup G).Normal := S.normal_of_subsingleton
      have dis : Disjoint (R : Subgroup G) (S : Subgroup G) := by
        refine disjoint_of_coprime_natCard ?_
        rw [cR, c3']; norm_num
      have SC : (S : Subgroup G) ≤ C := by
        intro y hy
        rw [hC, mem_centralizer_iff]
        intro x hx
        exact (commute_of_normal_of_disjoint _ _ Rn Sn dis x y hx hy).eq
      have d4 : 4 ∣ Nat.card C := by
        have := card_dvd_of_le RC
        rwa [cR] at this
      have d3 : 3 ∣ Nat.card C := c3' S ▸ card_dvd_of_le SC
      have d12 : 12 ∣ Nat.card C := by omega
      have Ct : C = ⊤ := by
        refine eq_top_of_card_eq C (Nat.dvd_antisymm (card_subgroup_dvd_card C) (G12 ▸ d12))
      have NC' : N ≤ C := by rw [Ct]; exact le_top
      exact bad (le_antisymm NC' CN)
    have := Nat.le_of_dvd (by norm_num) hdvd
    revert hdvd hmod ne
    generalize Nat.card (Sylow 3 G) = n at this ⊢
    interval_cases n <;> omega
  let act := MulAction.toPermHom G (Sylow 3 G)
  have inj : Function.Injective act := by
    rw [injective_iff_map_eq_one]
    intro k hk
    have mem : ∀ T : Sylow 3 G, k ∈ (T : Subgroup G) := by
      intro T
      have h1 : k • T = T := Equiv.Perm.ext_iff.mp hk T
      rw [Sylow.smul_eq_iff_mem_normalizer] at h1
      have e : normalizer ((T : Subgroup G) : Set G) = (T : Subgroup G) := by
        have h1 : (normalizer ((T : Subgroup G) : Set G)).index = 4 :=
          T.card_eq_index_normalizer.symm.trans n4
        have h2 := (normalizer ((T : Subgroup G) : Set G)).card_mul_index
        rw [h1, G12] at h2
        exact (eq_of_le_of_card_ge le_normalizer (by rw [c3']; omega)).symm
      exact e ▸ h1
    have : Finite (Sylow 3 G) := inferInstance
    have : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨T, T', hne⟩ := exists_pair_ne (Sylow 3 G)
    have dis : Disjoint (T : Subgroup G) (T' : Subgroup G) := by
      rw [disjoint_iff]
      have : Fact (Nat.card (T : Subgroup G)).Prime := ⟨by rw [c3']; exact Nat.prime_three⟩
      rcases ((T' : Subgroup G).subgroupOf (T : Subgroup G)).eq_bot_or_eq_top_of_prime_card with h | h
      · rw [inf_comm, ← disjoint_iff]
        exact subgroupOf_eq_bot.mp h
      · exfalso
        have le : (T : Subgroup G) ≤ T' := subgroupOf_eq_top.mp h
        exact hne (Sylow.ext (eq_of_le_of_card_ge le (by rw [c3', c3'])))
    exact Subgroup.disjoint_def.mp dis (mem T) (mem T')
  have : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let e4 : Sylow 3 G ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, n4])
  let f : G →* Equiv.Perm (Fin 4) := e4.permCongrHom.toMonoidHom.comp act
  have finj : Function.Injective f := e4.permCongrHom.injective.comp inj
  have cf : Nat.card f.range = 12 := by
    rw [← G12]; exact (Nat.card_congr (MonoidHom.ofInjective finj).toEquiv).symm
  have if2 : f.range.index = 2 := by
    have := f.range.card_mul_index
    have c24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    rw [cf, c24] at this; omega
  have := Equiv.Perm.eq_alternatingGroup_of_index_eq_two if2
  exact ⟨(MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr this)⟩

lemma solv {G : Type*} [Group G] [Finite G] {p q c d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (K : Subgroup G) [K.Normal] (h1 : Nat.card K = p ^ c) (h2 : K.index = q ^ d) : IsSolvable G := by
  have : Group.IsNilpotent K := (IsPGroup.of_card h1).isNilpotent
  have : Group.IsNilpotent (G ⧸ K) := (IsPGroup.of_card (p := q) (n := d) h2).isNilpotent
  exact solvable_of_ker_le_range K.subtype (QuotientGroup.mk' K)
    (by rw [QuotientGroup.ker_mk', range_subtype])

lemma part_d {G : Type*} [Group G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    (∀ R : Sylow (min p q) G, ¬ Nonempty (G ≃* A4) → NC (R : Subgroup G)) ∧
    (¬ Nonempty (G ≃* A4) → ∀ K : Sylow (max p q) G, (K : Subgroup G).Normal ∧
      ∀ R : Sylow (min p q) G, IsComplement' (K : Subgroup G) (R : Subgroup G)) ∧
    (∃ r, r.Prime ∧ r ∣ Nat.card G ∧ ∃ P : Sylow r G, (P : Subgroup G).Normal) ∧
      IsSolvable G ∧
    (∃ r, r.Prime ∧ r ∣ Nat.card G ∧ ∀ P : Sylow r G, NC (P : Subgroup G)) := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (by rw [hG]; exact (Nat.mul_pos (pow_pos hp.pos _) hq.pos).ne')
  obtain ⟨l, m, a, b, el, em, hl, hm, lm, ha, hb, hab, hG'⟩ : ∃ l m a b : ℕ, l = min p q ∧
      m = max p q ∧ l.Prime ∧ m.Prime ∧ l < m ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b = 3 ∧
      Nat.card G = l ^ a * m ^ b := by
    rcases lt_or_gt_of_ne pq with h | h
    · exact ⟨p, q, 2, 1, (min_eq_left h.le).symm, (max_eq_right h.le).symm, hp, hq, h, by omega,
        le_rfl, rfl, by rw [hG, pow_one]⟩
    · exact ⟨q, p, 1, 2, (min_eq_right h.le).symm, (max_eq_left h.le).symm, hq, hp, h, le_rfl,
        by omega, rfl, by rw [hG, pow_one, mul_comm]⟩
  rw [← el, ← em]
  have : Fact l.Prime := ⟨hl⟩
  have : Fact m.Prime := ⟨hm⟩
  have c : ∀ R : Sylow l G, ¬ Nonempty (G ≃* A4) → NC (R : Subgroup G) := by
    intro R h
    by_contra hc
    exact h (part_c hl hm lm ha hb hab hG' R hc)
  have lm' : ¬ l ∣ m ^ b := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hl hm).mp (hl.dvd_of_dvd_pow h)
    omega
  have ml' : ¬ m ∣ l ^ a := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hm hl).mp (hm.dvd_of_dvd_pow h)
    omega
  have cR : ∀ R : Sylow l G, Nat.card (R : Subgroup G) = l ^ a := fun R => by
    rw [R.card_eq_multiplicity, fact_of hl hG' lm']
  have cK : ∀ K : Sylow m G, Nat.card (K : Subgroup G) = m ^ b := fun K => by
    rw [K.card_eq_multiplicity, fact_of hm (by rw [hG', mul_comm]) ml']
  have d : ¬ Nonempty (G ≃* A4) → ∀ K : Sylow m G, (K : Subgroup G).Normal ∧
      ∀ R : Sylow l G, IsComplement' (K : Subgroup G) (R : Subgroup G) := by
    intro h K
    have key : (K : Subgroup G).Normal := by
      obtain ⟨R⟩ : Nonempty (Sylow l G) := inferInstance
      have hnc : normalizer ((R : Subgroup G) : Set G) ≤ centralizer ((R : Subgroup G) : Set G) :=
        le_of_eq (c R h)
      set K0 := (MonoidHom.transferSylow R hnc).ker with hK0
      have K0n : K0.Normal := by rw [hK0]; infer_instance
      have comp : IsComplement' K0 (R : Subgroup G) :=
        MonoidHom.ker_transferSylow_isComplement' R hnc
      have c0 : Nat.card K0 = m ^ b := by
        have := comp.card_mul_card
        rw [cR, hG', mul_comm (l ^ a)] at this
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hl.pos _) this
      let K1 : Sylow m G := Sylow.ofCard K0 (by
        rw [c0, fact_of hm (by rw [hG', mul_comm]) ml'])
      have K1n : (K1 : Subgroup G).Normal := K0n
      have := Sylow.unique_of_normal K1 K1n
      rw [Subsingleton.elim K K1]; exact K1n
    refine ⟨key, fun R => isComplement'_of_coprime (by rw [cK, cR, hG', mul_comm]) ?_⟩
    rw [cK, cR]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hm hl).mpr (by omega))
  refine ⟨c, d, ?_⟩
  by_cases h : Nonempty (G ≃* A4)
  · obtain ⟨e⟩ := h
    have G12 : Nat.card G = 12 := by rw [Nat.card_congr e.toEquiv, cardA4]
    obtain ⟨P0⟩ : Nonempty (Sylow 2 A4) := inferInstance
    have c4 : Nat.card (P0 : Subgroup A4) = 4 := by
      rw [P0.card_eq_multiplicity, fact_of Nat.prime_two (a := 2) (m := 3)
        (by rw [cardA4]; norm_num) (by norm_num)]; norm_num
    have P0n := (A4_two P0).2
    set K := (P0 : Subgroup A4).map e.symm.toMonoidHom with hK
    have Kn : K.Normal := P0n.map _ e.symm.surjective
    have Kc : Nat.card K = 2 ^ 2 := by
      rw [hK, card_map_of_injective e.symm.injective, c4]; norm_num
    have Ki : K.index = 3 ^ 1 := by
      have := K.card_mul_index
      rw [Kc, G12] at this; omega
    refine ⟨⟨2, Nat.prime_two, by rw [G12]; norm_num, Sylow.ofCard K (by
      rw [Kc, fact_of Nat.prime_two (a := 2) (m := 3) (by rw [G12]; norm_num) (by norm_num)]), Kn⟩,
      solv K Kc Ki, 3, Nat.prime_three, by rw [G12]; norm_num, fun P => ?_⟩
    obtain ⟨S⟩ : Nonempty (Sylow 3 A4) := inferInstance
    have c3' : Nat.card (S : Subgroup A4) = 3 := by
      rw [S.card_eq_multiplicity, fact_of Nat.prime_three (a := 1) (m := 4)
        (by rw [cardA4]; norm_num) (by norm_num), pow_one]
    set S' := (S : Subgroup A4).map e.symm.toMonoidHom with hS'
    have S'c : Nat.card S' = 3 := by
      rw [hS', card_map_of_injective e.symm.injective, c3']
    have : IsCyclic (S : Subgroup A4) := isCyclic_of_prime_card c3'
    have : IsMulCommutative (S : Subgroup A4) :=
      ⟨⟨fun x y => IsCyclic.commGroup.mul_comm x y⟩⟩
    have nS' : NC S' := NC_map e.symm _ (A4_three S).1
    have : IsCyclic S' := isCyclic_of_prime_card S'c
    have : IsMulCommutative S' := ⟨⟨fun x y => IsCyclic.commGroup.mul_comm x y⟩⟩
    obtain ⟨g, hg⟩ := sylow_conj S' (by
      rw [S'c, fact_of Nat.prime_three (a := 1) (m := 4) (by rw [G12]; norm_num) (by norm_num),
        pow_one]) P
    rw [hg]; exact NC_map _ _ nS'
  · obtain ⟨K⟩ : Nonempty (Sylow m G) := inferInstance
    have Kn := (d h K).1
    have Ki : (K : Subgroup G).index = l ^ a := by
      have := (K : Subgroup G).card_mul_index
      rw [cK, hG', mul_comm (l ^ a)] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hm.pos _) this
    refine ⟨⟨m, hm, ?_, K, Kn⟩, solv _ (cK K) Ki, l, hl, ?_, fun P => c P h⟩
    · rw [hG']
      exact Dvd.dvd.mul_left (dvd_pow_self m (by omega)) _
    rw [hG']
    exact Dvd.dvd.mul_right (dvd_pow_self l (by omega)) _

end TwentyThree

attribute [local instance] two_prime three_prime

/-- x.grp.extensions.mixed-sheet.23.solution -/
theorem mixed23 :
    -- (a) `A₄`
    ((∀ P : Sylow 2 A4, ¬ NC (P : Subgroup A4) ∧ (P : Subgroup A4).Normal) ∧
     (∀ P : Sylow 3 A4, NC (P : Subgroup A4) ∧ ∃ K : Subgroup A4, K.Normal ∧
        (∀ x, x ∈ K ↔ x * x = 1) ∧ IsComplement' K (P : Subgroup A4))) ∧
    -- (a) `D₆`
    ((∀ P : Sylow 2 (DihedralGroup 6), NC (P : Subgroup (DihedralGroup 6)) ∧
        ∃ K : Subgroup (DihedralGroup 6), K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ D6three) ∧
          IsComplement' K (P : Subgroup (DihedralGroup 6))) ∧
     (∀ P : Sylow 3 (DihedralGroup 6),
        ¬ NC (P : Subgroup (DihedralGroup 6)) ∧ (P : Subgroup (DihedralGroup 6)).Normal)) ∧
    -- (a) `Dic₃`
    ((∀ P : Sylow 2 (QuaternionGroup 3), NC (P : Subgroup (QuaternionGroup 3)) ∧
        ∃ K : Subgroup (QuaternionGroup 3), K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ Q3three) ∧
          IsComplement' K (P : Subgroup (QuaternionGroup 3))) ∧
     (∀ P : Sylow 3 (QuaternionGroup 3),
        ¬ NC (P : Subgroup (QuaternionGroup 3)) ∧ (P : Subgroup (QuaternionGroup 3)).Normal)) ∧
    -- (b) `F₂₀`
    ((∀ P : Sylow 2 F20, NC (P : Subgroup F20) ∧ ∃ K : Subgroup F20, K.Normal ∧
        (∀ x, x ∈ K ↔ x ∈ F5) ∧ IsComplement' K (P : Subgroup F20)) ∧
     (∀ P : Sylow 5 F20, ¬ NC (P : Subgroup F20) ∧ (P : Subgroup F20).Normal)) ∧
    -- (b) `D₉`
    ((∀ P : Sylow 2 (DihedralGroup 9), NC (P : Subgroup (DihedralGroup 9)) ∧
        ∃ K : Subgroup (DihedralGroup 9), K.Normal ∧ (∀ x, x ∈ K ↔ x ∈ D9three) ∧
          IsComplement' K (P : Subgroup (DihedralGroup 9))) ∧
     (∀ P : Sylow 3 (DihedralGroup 9),
        ¬ NC (P : Subgroup (DihedralGroup 9)) ∧ (P : Subgroup (DihedralGroup 9)).Normal)) ∧
    -- (c) and (d)
    (∀ (G : Type*) [Group G] (p q : ℕ), p.Prime → q.Prime → p ≠ q → Nat.card G = p ^ 2 * q →
      (∀ R : Sylow (min p q) G, ¬ Nonempty (G ≃* A4) → NC (R : Subgroup G)) ∧
      (¬ Nonempty (G ≃* A4) → ∀ K : Sylow (max p q) G, (K : Subgroup G).Normal ∧
        ∀ R : Sylow (min p q) G, IsComplement' (K : Subgroup G) (R : Subgroup G)) ∧
      (∃ r, r.Prime ∧ r ∣ Nat.card G ∧ ∃ P : Sylow r G, (P : Subgroup G).Normal) ∧
      IsSolvable G ∧
      (∃ r, r.Prime ∧ r ∣ Nat.card G ∧ ∀ P : Sylow r G, NC (P : Subgroup G))) :=
  ⟨⟨A4_two, A4_three⟩, ⟨D6_two, D6_three⟩, ⟨Q3_two, Q3_three⟩, ⟨F20_two, F20_five⟩,
    ⟨D9_two, D9_three⟩, fun G _ p q hp hq pq hG => part_d hp hq pq hG⟩

end Arche.Lessons.Sol.L5.B16
