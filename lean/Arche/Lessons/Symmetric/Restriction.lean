import Arche.Lessons.Symmetric.Classification

/-!
# Going down to a smaller symmetric group

`emb h` lets `S_k` act on the first `k` of `n` labels. For a representation of `S_n` the part that
belongs to a shape `μ` with `k` boxes is the sum of the images of all homomorphisms from the Specht
module `S^μ` to the restriction to `S_k`.
-/
namespace Arche.Lessons.Symmetric.Restriction
open Arche.Lessons.Symmetric.Shared Arche.Lessons.Symmetric.Standard Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Submodule Arche.Lessons.Symmetric.Classification Finset Module
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape f)
open Representation (IsIrreducible IntertwiningMap)
noncomputable section
open Classical
set_option linter.unusedSectionVars false
variable {n k l : ℕ}

/-- `S_k` as the group of the permutations of `n` labels that fix all labels from `k` on. -/
def emb (h : k ≤ n) : G k →* G n := Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb h)

lemma emb_low (h : k ≤ n) (p : G k) (x : Fin k) : emb h p (Fin.castLE h x) = Fin.castLE h (p x) :=
  Equiv.Perm.viaEmbedding_apply p (Fin.castLEEmb h) x

lemma emb_high (h : k ≤ n) (p : G k) (x : Fin n) (hx : k ≤ x.val) : emb h p x = x := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem p (Fin.castLEEmb h) x ?_
  rintro ⟨y, rfl⟩
  have := y.isLt
  simp at hx
  omega

lemma emb_sign (h : k ≤ n) (p : G k) : Equiv.Perm.sign (emb h p) = Equiv.Perm.sign p := by
  unfold emb Equiv.Perm.viaEmbeddingHom Equiv.Perm.extendDomainHom
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  convert Equiv.Perm.sign_extendDomain p
    (Equiv.ofInjective (Fin.castLEEmb h) (Fin.castLEEmb h).injective)

lemma emb_emb (h : k ≤ l) (g : l ≤ n) (p : G k) : emb g (emb h p) = emb (h.trans g) p := by
  apply Equiv.ext
  intro x
  by_cases hl : x.val < l
  · have ex : x = Fin.castLE g ⟨x.val, hl⟩ := rfl
    rw [ex, emb_low]
    by_cases hk : x.val < k
    · have ey : (⟨x.val, hl⟩ : Fin l) = Fin.castLE h ⟨x.val, hk⟩ := rfl
      have ez : Fin.castLE g ⟨x.val, hl⟩ = Fin.castLE (h.trans g) ⟨x.val, hk⟩ := rfl
      rw [ez, emb_low, ey, emb_low]
      rfl
    · rw [emb_high h p _ (not_lt.mp hk)]
      exact (emb_high (h.trans g) p _ (not_lt.mp hk)).symm
  · rw [emb_high g _ x (not_lt.mp hl), emb_high (h.trans g) p x (by omega)]

lemma emb_refl (p : G n) : emb le_rfl p = p := by
  apply Equiv.ext
  intro x
  exact emb_low le_rfl p x

/-- A permutation of the labels that fixes the labels from `k` on comes from `S_k`. -/
lemma emb_ex (h : k ≤ n) (p : G n) (fix : ∀ x : Fin n, k ≤ x.val → p x = x) :
    ∃ q, emb h q = p := by
  have low (x : Fin k) : (p (Fin.castLE h x)).val < k := by
    by_contra! g
    have := p.injective (fix _ g)
    rw [this] at g
    have := x.isLt
    simp at g
    omega
  let q : Fin k → Fin k := fun x => ⟨(p (Fin.castLE h x)).val, low x⟩
  have inj : Function.Injective q := by
    intro x y e
    have : p (Fin.castLE h x) = p (Fin.castLE h y) := Fin.ext (Fin.mk.inj e)
    exact Fin.castLE_injective h (p.injective this)
  refine ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj), Equiv.ext fun x => ?_⟩
  by_cases hx : x.val < k
  · have ex : x = Fin.castLE h ⟨x.val, hx⟩ := rfl
    rw [ex, emb_low]
    rfl
  · rw [emb_high h _ x (not_lt.mp hx), fix x (not_lt.mp hx)]

variable (K : Type) [Field K] [CharZero K]

/-- Every endomorphism of a Specht module is a scalar. -/
lemma scalar (a : Shape n) (φ : (srep K a).IntertwiningMap (srep K a)) :
    ∃ c : K, ∀ x, φ x = c • x := by
  have := nontrivial_Sp K a
  have ne : (1 : (srep K a).IntertwiningMap (srep K a)) ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : Sp K a)
    exact hx (congrArg (fun f : (srep K a).IntertwiningMap (srep K a) => f x) h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ ne).mp (end_one K a) φ
  exact ⟨c, fun x => (congrArg (fun f : (srep K a).IntertwiningMap (srep K a) => f x) hc).symm⟩

section
variable {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- The part of a representation of `S_k` that belongs to the shape `μ`: the sum of the images of
all homomorphisms from the Specht module. -/
def isoPart (σ : Representation K (G k) W) (μ : Shape k) : Submodule K W :=
  ⨆ g : (srep K μ).IntertwiningMap σ, LinearMap.range g.toLinearMap

lemma mem_isoPart {σ : Representation K (G k) W} {μ : Shape k} (g : (srep K μ).IntertwiningMap σ)
    (x : Sp K μ) : g x ∈ isoPart K σ μ :=
  Submodule.mem_iSup_of_mem g ⟨x, rfl⟩

lemma isoPart_ind {σ : Representation K (G k) W} {μ : Shape k} {P : W → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ (g : (srep K μ).IntertwiningMap σ) x, P (g x)) {x : W} (hx : x ∈ isoPart K σ μ) :
    P x := by
  induction hx using Submodule.iSup_induction' with
  | mem g x hx => obtain ⟨y, rfl⟩ := hx; exact gen g y
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

/-- The class sum that singles out the shape `μ`. -/
def E (σ : Representation K (G k) W) (μ : Shape k) : W →ₗ[K] W :=
  ((finrank K (Sp K μ) : K) * (Nat.card (G k) : K)⁻¹) •
    ∑ p : G k, (srep K μ).character p⁻¹ • σ p

lemma E_apply (σ : Representation K (G k) W) (μ : Shape k) (x : W) : E K σ μ x =
    ((finrank K (Sp K μ) : K) * (Nat.card (G k) : K)⁻¹) •
      ∑ p : G k, (srep K μ).character p⁻¹ • σ p x := by
  simp [E, LinearMap.sum_apply]

lemma E_hom {σ : Representation K (G k) W} {τ : Representation K (G k) U} (μ : Shape k)
    (g : σ.IntertwiningMap τ) (x : W) : g (E K σ μ x) = E K τ μ (g x) := by
  rw [E_apply, E_apply, map_smul, map_sum]
  congr 1
  exact sum_congr rfl fun p _ => by rw [map_smul, g.isIntertwining]

lemma E_comm (σ : Representation K (G k) W) (μ : Shape k) (q : G k) (x : W) :
    E K σ μ (σ q x) = σ q (E K σ μ x) := by
  rw [E_apply, E_apply, map_smul, map_sum]
  congr 1
  refine sum_bij' (fun p _ => q⁻¹ * p * q) (fun p _ => q * p * q⁻¹) (fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun _ _ => by group) (fun _ _ => by group) fun p _ => ?_
  have c : (srep K μ).character (q⁻¹ * p * q)⁻¹ = (srep K μ).character p⁻¹ := by
    rw [← Representation.char_conj (srep K μ) p⁻¹ q⁻¹]
    exact congrArg _ (by group)
  rw [map_smul, c, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  congr 3
  group

/-- By Schur's lemma the class sum is `1` or `0` on a Specht module. -/
lemma E_specht (μ ν : Shape k) (x : Sp K ν) : E K (srep K ν) μ x = if ν = μ then x else 0 := by
  let φ : (srep K ν).IntertwiningMap (srep K ν) :=
    ⟨E K (srep K ν) μ, fun q => LinearMap.ext fun x => E_comm K (srep K ν) μ q x⟩
  obtain ⟨c, hc⟩ := scalar K ν φ
  have hE : E K (srep K ν) μ = c • LinearMap.id := LinearMap.ext hc
  have tr := congrArg (LinearMap.trace K (Sp K ν)) hE
  have left : LinearMap.trace K (Sp K ν) (E K (srep K ν) μ) = (finrank K (Sp K μ) : K) *
      (finrank K ((srep K μ).IntertwiningMap (srep K ν)) : K) := by
    rw [← Induction.Support.pr_char, E, map_smul, map_sum, smul_eq_mul, mul_assoc]
    unfold Induction.Support.pr
    congr 2
    refine sum_congr (by congr!) fun p _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [left, map_smul, LinearMap.trace_id, smul_eq_mul] at tr
  have := nontrivial_Sp K ν
  have pos : (finrank K (Sp K ν) : K) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  have c1 : c = if ν = μ then 1 else 0 := by
    split_ifs with h
    · subst h
      rw [end_one, Nat.cast_one, mul_one] at tr
      exact mul_right_cancel₀ pos (tr.symm.trans (one_mul _).symm)
    · have := irreducible K μ
      have := irreducible K ν
      rw [Multiplicity.hom_irr _ _ (end_one K μ), ite_eq_right (fun e => h (distinct K e).symm),
        Nat.cast_zero, mul_zero] at tr
      exact (mul_eq_zero.mp tr.symm).resolve_right pos
  rw [hE, LinearMap.smul_apply, c1]
  split_ifs <;> simp

lemma E_part {σ : Representation K (G k) W} (μ ν : Shape k) {x : W} (hx : x ∈ isoPart K σ ν) :
    E K σ μ x = if ν = μ then x else 0 := by
  refine isoPart_ind K (P := fun x => E K σ μ x = if ν = μ then x else 0) (by simp) ?_ ?_ hx
  · intro x y hx hy
    simp only [map_add, hx, hy]
    split_ifs <;> simp
  · intro g x
    simp only [← E_hom, E_specht]
    split_ifs
    · rfl
    · exact map_zero _

/-- The part of the restriction to `S_k` that belongs to `μ`. -/
abbrev low (σ : Representation K (G n) W) (h : k ≤ n) (μ : Shape k) : Submodule K W :=
  isoPart K (σ.comp (emb h)) μ

lemma low_top (d : Shape n) : low K (srep K d) le_rfl d = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  let g : (srep K d).IntertwiningMap ((srep K d).comp (emb le_rfl)) :=
    ⟨LinearMap.id, fun p => by rw [MonoidHom.comp_apply, emb_refl]; rfl⟩
  exact mem_isoPart K g x

/-- Going down in two steps. -/
lemma low_trans {τ : Representation K (G l) U} {σ : Representation K (G n) W} (h : k ≤ l)
    (g : l ≤ n) (i : τ.IntertwiningMap (σ.comp (emb g))) (μ : Shape k) {x : U}
    (hx : x ∈ low K τ h μ) : i x ∈ low K σ (h.trans g) μ := by
  refine isoPart_ind K (P := fun x => i x ∈ low K σ (h.trans g) μ) ?_ ?_ ?_ hx
  · simp only [map_zero, Submodule.zero_mem]
  · intro x y hx hy
    simp only [map_add]
    exact Submodule.add_mem _ hx hy
  · intro j x
    let q : (srep K μ).IntertwiningMap (σ.comp (emb (h.trans g))) :=
      ⟨i.toLinearMap.comp j.toLinearMap, fun p => LinearMap.ext fun y => by
        change i (j (srep K μ p y)) = σ (emb (h.trans g) p) (i (j y))
        rw [j.isIntertwining, ← emb_emb h g]
        exact IntertwiningMap.isIntertwining τ (σ.comp (emb g)) i (emb h p) (j y)⟩
    exact mem_isoPart K q x
end

end
end Arche.Lessons.Symmetric.Restriction
