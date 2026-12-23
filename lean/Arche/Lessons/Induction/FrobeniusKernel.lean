import Arche.Lessons.Induction.Support
import Arche.Lessons.Characters.Average

/-!
# Frobenius' theorem on the kernel (`grp.induction.frobenius-kernel`)
-/
noncomputable section
namespace Arche.Lessons.Induction.FrobeniusKernel
open Representation Module Support
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable {G : Type*} [Group G] [Finite G]

section Kernel
open Polynomial
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An element with `χ(x) = χ(1)` is in the kernel, because the eigenvalues have absolute value `1`
and their sum is the degree. -/
lemma mem_ker (ρ : Representation ℂ G V) (x : G) (h : ρ.character x = ρ.character 1) :
    ρ x = 1 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact Subsingleton.elim _ _
  let T : End ℂ V := ρ x
  let n := Fintype.card G
  have hp : T ^ n = 1 := by rw [show T = ρ x from rfl, ← map_pow, pow_card_eq_one, map_one]
  have hs : T.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1 : ℂ) (n := n)
        (by exact_mod_cast (Fintype.card_pos (α := G)).ne') one_ne_zero).squarefree ?_
    simp [hp]
  let L := T.charpoly.roots.toList
  have splitT := IsAlgClosed.splits T.charpoly
  have len : L.length = finrank ℂ V := by
    simp [L, ← splitT.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  have : NeZero L.length := ⟨len ▸ (finrank_pos (R := ℂ) (M := V)).ne'⟩
  have ev (y : ℂ) : y ∈ L ↔ T.HasEigenvalue y := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly]
    simp [L, mem_roots T.charpoly_monic.ne_zero]
  have root (i : Fin L.length) : ∃ k : ℕ, 0 < k ∧ L.get i ^ k = 1 := by
    obtain ⟨v, hv⟩ := ((ev _).mp (List.get_mem L i)).exists_hasEigenvector
    have e := End.HasEigenvector.pow_apply hv n
    rw [hp] at e
    exact ⟨n, Fintype.card_pos, smul_left_injective ℂ hv.2 (e.symm.trans (one_smul ℂ v).symm)⟩
  have total : ∑ i, L.get i = Fintype.card (Fin L.length) * (1 : ℂ) := by
    rw [← List.sum_ofFn, List.ofFn_get, Fintype.card_fin, len, mul_one, ← char_one ρ, ← h]
    exact (Multiset.sum_toList _).trans (End.trace_eq_sum_roots_charpoly_of_splits splitT).symm
  have same := Characters.Average.equality L.get root 1 total (by simp)
  have all : ⊤ ≤ T.eigenspace 1 := by
    rw [← hs.iSup_eigenspace_eq_top]
    apply iSup_le
    intro y
    by_cases hy : T.HasEigenvalue y
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((ev y).mpr hy)
      rw [← hi, same]
    · have hbot : T.eigenspace y = ⊥ := Classical.byContradiction fun hne => hy hne
      rw [hbot]; exact bot_le
  refine LinearMap.ext fun v => ?_
  have := End.mem_eigenspace_iff.mp (all (show v ∈ (⊤ : Submodule ℂ V) from trivial))
  rwa [one_smul] at this

/-- An element on which all irreducible characters take their degree as value is `1`. -/
lemma eq_one (y : G) (h : ∀ ψ ∈ Irr ℂ G, ψ y = ψ 1) : y = 1 := by
  -- compare the values of the character induced from the trivial subgroup
  have reg : ind (⊥ : Subgroup G).subtype (1 : (⊥ : Subgroup G) → ℂ) ∈ Chars ℂ G :=
    chars_ind _ chars_one
  have all : ∀ f ∈ AddSubgroup.closure (Irr ℂ G), f y = f 1 := by
    intro f hf
    induction hf using AddSubgroup.closure_induction with
    | mem f hf => exact h f hf
    | zero => rfl
    | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb]
    | neg a _ ha => simp only [Pi.neg_apply, ha]
  have e := all _ (chars_sub reg)
  by_contra hy
  have ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 : ind (⊥ : Subgroup G).subtype (1 : (⊥ : Subgroup G) → ℂ) y = 0 := by
    rw [ind_subgroup, Finset.sum_eq_zero, mul_zero]
    intro g _
    refine dite_eq_right fun hm => hy ?_
    rw [Subgroup.mem_bot] at hm
    simpa [mul_inv_eq_one] using hm
  rw [h1, ind_one _ (Subgroup.subtype_injective _)] at e
  simp only [Pi.one_apply, mul_one] at e
  have ne' : (Nat.card (⊥ : Subgroup G) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  exact mul_ne_zero (inv_ne_zero ne') ne e.symm
end Kernel

/-- The set `N`: `1` and the elements that lie in no conjugate `g H g⁻¹`. -/
def N (H : Subgroup G) : Set G := {x | x = 1 ∨ ∀ g : G, x ∉ H.map (MulAut.conj g).toMonoidHom}

omit [Finite G] in
lemma mem_conj (H : Subgroup G) (g x : G) :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

section Main
variable (H : Subgroup G) (hH : ∀ g : G, g ∉ H → H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥)
include hH

omit [Finite G] in
lemma in_H {x g : G} (hx : x ∈ H) (h1 : x ≠ 1) (h : g⁻¹ * x * g ∈ H) : g ∈ H := by
  by_contra hg
  have : x ∈ H ⊓ H.map (MulAut.conj g).toMonoidHom := ⟨hx, (mem_conj H g x).mpr h⟩
  rw [hH g hg, Subgroup.mem_bot] at this
  exact h1 this

/-- Step 1. `|N| |H| = |G|`: the elements outside `N` are the `g h g⁻¹` with one `g` from each
coset of `H` and `h ≠ 1` in `H`. -/
lemma card_N : Nat.card (N H) * Nat.card H = Nat.card G := by
  let F : (G ⧸ H) × {h : H // h ≠ 1} → {x // x ∉ N H} := fun a =>
    ⟨a.1.out * a.2.1.1 * a.1.out⁻¹, by
      rintro (h | h)
      · exact a.2.2 (Subtype.ext (by simpa [mul_inv_eq_one] using h))
      · exact h a.1.out ⟨a.2.1.1, a.2.1.2, rfl⟩⟩
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨q, h, hh⟩ ⟨r, k, hk⟩ e
      have e1 : q.out * h.1 * q.out⁻¹ = r.out * k.1 * r.out⁻¹ := congrArg Subtype.val e
      have e2 : (r.out⁻¹ * q.out)⁻¹ * k.1 * (r.out⁻¹ * q.out) = h.1 := by
        have : h.1 = q.out⁻¹ * (q.out * h.1 * q.out⁻¹) * q.out := by simp [mul_assoc]
        rw [this, e1]; simp [mul_assoc]
      have m := in_H H hH k.2 (fun h => hk (Subtype.ext h)) (e2 ▸ h.2)
      have qr : q = r := by
        rw [← Quotient.out_eq' q, ← Quotient.out_eq' r]
        exact (QuotientGroup.eq.mpr m).symm
      subst qr
      have : h = k := Subtype.ext (mul_left_cancel (mul_right_cancel e1))
      subst this
      rfl
    · rintro ⟨x, hx⟩
      have hx' : x ≠ 1 ∧ ∃ g : G, x ∈ H.map (MulAut.conj g).toMonoidHom := by
        simpa [N, not_or] using hx
      obtain ⟨h1, g, hg⟩ := hx'
      rw [mem_conj] at hg
      let q : G ⧸ H := QuotientGroup.mk g
      have m : g⁻¹ * q.out ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' q).symm
      have m' : q.out⁻¹ * x * q.out ∈ H := by
        have := H.mul_mem (H.mul_mem (H.inv_mem m) hg) m
        convert! this using 1
        group
      refine ⟨⟨q, ⟨_, m'⟩, fun h => h1 ?_⟩, Subtype.ext ?_⟩
      · have : q.out⁻¹ * x * q.out = 1 := congrArg Subtype.val h
        have h2 : x = q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ := by group
        rw [h2, this]; simp
      · change q.out * (q.out⁻¹ * x * q.out) * q.out⁻¹ = x
        group
  have c1 := Nat.card_congr (Equiv.ofBijective F bij)
  rw [Nat.card_prod, ← Subgroup.index_eq_card] at c1
  have c2 : Nat.card {h : H // h ≠ 1} + 1 = Nat.card H := by
    have := Nat.card_congr (Equiv.sumCompl fun h : H => h = 1)
    rw [Nat.card_sum, Nat.card_unique] at this
    change 1 + Nat.card {h : H // h ≠ 1} = _ at this
    omega
  have c3 : Nat.card (N H) + Nat.card {x // x ∉ N H} = Nat.card G := by
    rw [← Nat.card_congr (Equiv.sumCompl fun x : G => x ∈ N H), Nat.card_sum]
  have c4 := H.card_mul_index
  have c5 : H.index * Nat.card {h : H // h ≠ 1} + H.index = Nat.card G := by
    rw [← c4, ← c2]; ring
  have : Nat.card (N H) = H.index := by omega
  rw [this, mul_comm]; exact c4

/-- Step 2. If `φ` is a class function on `H` with `φ(1) = 0`, then `Res Ind φ = φ`. -/
lemma res_ind (φ : H → ℂ) (cls : ∀ g x, φ (g * x * g⁻¹) = φ x) (h0 : φ 1 = 0) (x : H) :
    ind H.subtype φ x.1 = φ x := by
  have ne : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_cases h1 : x = 1
  · subst h1
    have := ind_one H.subtype H.subtype_injective φ
    rw [h0, mul_zero] at this
    rw [h0]; exact this
  · rw [ind_subgroup]
    have term (g : G) : (if m : g * x.1 * g⁻¹ ∈ H then φ ⟨g * x.1 * g⁻¹, m⟩ else 0) =
        if g ∈ H then φ x else 0 := by
      by_cases hg : g ∈ H
      · have m : g * x.1 * g⁻¹ ∈ H := H.mul_mem (H.mul_mem hg x.2) (H.inv_mem hg)
        rw [dite_eq_left m, ite_eq_left hg]
        exact cls ⟨g, hg⟩ x
      · have m : ¬ g * x.1 * g⁻¹ ∈ H := fun m => hg (by
          have := in_H H hH (g := g⁻¹) x.2 (fun h => h1 (Subtype.ext h)) (by simpa using m)
          simpa using H.inv_mem this)
        rw [dite_eq_right m, ite_eq_right hg]
    simp_rw [term]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.univ.filter fun g => g ∈ H).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [this, inv_mul_cancel_left₀ ne]

omit hH in
/-- Step 2. In this case `Ind φ` is `0` on `N`. -/
lemma ind_N (φ : H → ℂ) (h0 : φ 1 = 0) (x : G) (hx : x ∈ N H) : ind H.subtype φ x = 0 := by
  by_cases h1 : x = 1
  · rw [h1, ind_one _ H.subtype_injective, h0, mul_zero]
  · rw [ind_subgroup, Finset.sum_eq_zero, mul_zero]
    intro g _
    refine dite_eq_right fun m => ?_
    exact hx.resolve_left h1 g⁻¹ ((mem_conj H g⁻¹ x).mpr (by simpa using m))

/-- Step 3. Every irreducible character `ψ ≠ 1` of `H` is the restriction of an irreducible
character `χ` of `G` with `χ(x) = χ(1)` for `x ∈ N`. -/
lemma extend (ψ : H → ℂ) (hψ : ψ ∈ Irr ℂ H) (ne : ψ ≠ 1) :
    ∃ χ ∈ Irr ℂ G, (∀ x : H, χ x.1 = ψ x) ∧ ∀ x ∈ N H, χ x = χ 1 := by
  obtain ⟨d, _, hd⟩ := irr_one hψ
  have one (M : Type _) [Group M] [Finite M] : pr (1 : M → ℂ) 1 = 1 := by
    have : (Nat.card M : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    simp [pr, ← Nat.card_eq_fintype_card, this]
  have oneIrr : (1 : H → ℂ) ∈ Irr ℂ H :=
    irr_of_norm (AddSubgroup.subset_closure chars_one) (one H) (n := 1) (by simp)
  have orth : pr ψ 1 = 0 := by
    obtain ⟨k, τ, _, rfl⟩ := hψ
    obtain ⟨l, τ', _, h⟩ := oneIrr
    rw [← h] at ne ⊢
    exact pr_ne _ _ ne
  let φ : H → ℂ := ψ + (-d : ℂ) • 1
  have φ1 : φ 1 = 0 := by simp [φ, hd]
  have vψ : ψ ∈ Virt ℂ H := AddSubgroup.subset_closure (irr_sub hψ)
  have dv (M : Type _) [Group M] [Finite M] : (d : ℂ) • (1 : M → ℂ) ∈ Virt ℂ M := by
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (AddSubgroup.subset_closure chars_one) d
  have vφ : φ ∈ Virt ℂ H := by
    change ψ + (-d : ℂ) • 1 ∈ _
    rw [neg_smul]
    exact add_mem vψ (neg_mem (dv H))
  have φ_one : pr φ 1 = -d := by
    rw [pr_add, pr_smul, orth, one]; ring
  have φφ : pr φ φ = 1 + d ^ 2 := by
    change pr (ψ + (-d : ℂ) • 1) φ = _
    rw [pr_add, pr_smul, pr_symm 1 φ, φ_one, pr_symm ψ φ, pr_add, pr_smul, pr_self hψ,
      pr_symm 1 ψ, orth]
    ring
  let I : G → ℂ := ind H.subtype φ
  have res (x : H) : I x.1 = φ x := res_ind H hH φ (fun g x => virt_conj vφ g x) φ1 x
  have II : pr I I = 1 + d ^ 2 := by
    rw [reciprocity _ _ _ (fun g x => ind_conj _ _ _ _)]
    rw [show (fun h : H => I (H.subtype h)) = φ from funext res, φφ]
  have I1 : pr I 1 = -d := by
    rw [reciprocity _ _ _ (by simp)]
    exact φ_one
  let χ : G → ℂ := I + (d : ℂ) • 1
  have vχ : χ ∈ Virt ℂ G :=
    add_mem (ind_closure H.subtype (fun s hs => AddSubgroup.subset_closure (chars_ind _ hs)) vφ)
      (dv G)
  have χχ : pr χ χ = 1 := by
    have h1 : pr I χ = 1 := by
      rw [pr_symm, pr_add, pr_smul, II, pr_symm 1 I, I1]; ring
    have h2 : pr 1 χ = 0 := by
      rw [pr_symm, pr_add, pr_smul, I1, one]; ring
    change pr (I + (d : ℂ) • 1) χ = 1
    rw [pr_add, pr_smul, h1, h2]; ring
  have onN (x : G) (hx : x ∈ N H) : χ x = d := by
    change I x + (d : ℂ) * 1 = d
    rw [show I x = 0 from ind_N H φ φ1 x hx]; ring
  have χ1 : χ 1 = d := onN 1 (Or.inl rfl)
  refine ⟨χ, irr_of_norm vχ χχ χ1, fun x => ?_, fun x hx => by rw [onN x hx, χ1]⟩
  change I x.1 + (d : ℂ) * 1 = ψ x
  rw [res]
  change ψ x + (-d : ℂ) * 1 + d * 1 = ψ x
  ring

/-- `grp.induction.frobenius-kernel.proof`, for subgroups. If `H ∩ g H g⁻¹ = 1` for all `g ∉ H`,
the set `N` of `1` and of the elements in no conjugate of `H` is a normal subgroup, `G = N H` and
`N ∩ H = 1`. (For `H = 1` and `H = G` this holds as well.) -/
theorem kernel : ∃ K : Subgroup G, (K : Set G) = N H ∧ K.Normal ∧
    (∀ g : G, ∃ n ∈ K, ∃ h ∈ H, g = n * h) ∧ K ⊓ H = ⊥ := by
  -- the intersection of the kernels
  let J := {ψ : H → ℂ // ψ ∈ Irr ℂ H ∧ ψ ≠ 1}
  choose χ hχ res onN using fun ψ : J => extend H hH ψ.1 ψ.2.1 ψ.2.2
  choose n ρ hρ char using hχ
  let K : Subgroup G := ⨅ ψ : J, (ρ ψ).ker
  have nK : K.Normal := Subgroup.normal_iInf_normal fun ψ => inferInstance
  have NK (x : G) (hx : x ∈ N H) : x ∈ K := by
    refine Subgroup.mem_iInf.mpr fun ψ => ?_
    exact mem_ker (ρ ψ) x (by rw [char]; exact onN ψ x hx)
  have KH (y : G) (hy : y ∈ H) (hK : y ∈ K) : y = 1 := by
    have : (⟨y, hy⟩ : H) = 1 := by
      refine eq_one _ fun ψ hψ => ?_
      by_cases h1 : ψ = 1
      · rw [h1]; rfl
      · let ψ' : J := ⟨ψ, hψ, h1⟩
        have a : ρ ψ' y = 1 := Subgroup.mem_iInf.mp hK ψ'
        have b : (ρ ψ').character y = (ρ ψ').character 1 := by unfold character; rw [a, map_one (ρ ψ')]
        rw [char] at b
        exact (res ψ' ⟨y, hy⟩).symm.trans (b.trans (res ψ' 1))
    exact congrArg Subtype.val this
  have eq : (K : Set G) = N H := by
    refine Set.Subset.antisymm (fun x hx => ?_) NK
    by_contra h
    have h' : x ≠ 1 ∧ ∃ g : G, x ∈ H.map (MulAut.conj g).toMonoidHom := by
      simpa [N, not_or] using h
    obtain ⟨h1, g, hg⟩ := h'
    rw [mem_conj] at hg
    have := KH _ hg (by simpa using nK.conj_mem x hx g⁻¹)
    have h2 : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    exact h1 (by rw [h2, this]; simp)
  have bot : K ⊓ H = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr fun y hy => KH y hy.2 hy.1
  have card : Nat.card K * Nat.card H = Nat.card G := by
    rw [← card_N H hH, ← eq]; rfl
  refine ⟨K, eq, nK, fun g => ?_, bot⟩
  obtain ⟨⟨k, h⟩, e⟩ := (Subgroup.isComplement'_of_card_mul_and_disjoint card
    (disjoint_iff.mpr bot)).2 g
  exact ⟨k, k.2, h, h.2, e.symm⟩
end Main

/-- `grp.induction.frobenius-kernel.proof`, for actions. Let `G` act transitively on a finite set
such that only `1` fixes two points. Then `1` and the elements without fixed points form a normal
subgroup. (It is not needed here that some element `≠ 1` fixes a point.) -/
theorem action {X : Type*} [MulAction G X] [MulAction.IsPretransitive G X] [Nonempty X]
    (two : ∀ (g : G) (a b : X), a ≠ b → g • a = a → g • b = b → g = 1) :
    ∃ K : Subgroup G, K.Normal ∧ (K : Set G) = {g | g = 1 ∨ ∀ a : X, g • a ≠ a} := by
  obtain ⟨a⟩ := ‹Nonempty X›
  let H := MulAction.stabilizer G a
  have fix (g x : G) : g⁻¹ * x * g ∈ H ↔ x • (g • a) = g • a := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  obtain ⟨K, hK, nK, -, -⟩ := kernel H fun g hg => by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    refine two x a (g • a) (fun e => hg e.symm) hx.1 ?_
    exact (fix g x).mp ((mem_conj H g x).mp hx.2)
  refine ⟨K, nK, ?_⟩
  rw [hK]
  ext x
  refine or_congr Iff.rfl ⟨fun h b => ?_, fun h g => ?_⟩
  · obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
    exact fun e => h g ((mem_conj H g x).mpr ((fix g x).mpr e))
  · exact fun e => h (g • a) ((fix g x).mp ((mem_conj H g x).mp e))
end Arche.Lessons.Induction.FrobeniusKernel
