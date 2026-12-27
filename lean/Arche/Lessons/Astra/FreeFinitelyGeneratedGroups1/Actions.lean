import Mathlib

namespace Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Actions
open Equiv Subgroup
variable {G : Type*} [Group G] {n d : ℕ}

abbrev Subs (G : Type*) [Group G] (n : ℕ) := {H : Subgroup G // H.index = n}
abbrev Transitive (G : Type*) [Group G] (n : ℕ) :=
  {ρ : G →* Perm (Fin n) // ∀ x y, ∃ g, ρ g x = y}
abbrev Numbered (G : Type*) [Group G] (n : ℕ) :=
  Σ H : Subs G n, (G ⧸ H.val ≃ Fin n)

def transport (H : Subgroup G) (e : G ⧸ H ≃ Fin n) : G →* Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))

lemma move (H : Subgroup G) (e : G ⧸ H ≃ Fin n) (g a : G) :
    transport H e g (e ↑a) = e ↑(g*a) := by
  change e (g • e.symm (e ↑a)) = _
  rw [symm_apply_apply, MulAction.Quotient.smul_coe, smul_eq_mul]

def encode (z : Numbered G n) : Transitive G n × Fin n :=
  (⟨transport z.1.val z.2, by
    intro x y
    obtain ⟨a,rfl⟩ := z.2.surjective x
    obtain ⟨b,rfl⟩ := z.2.surjective y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨b*a⁻¹, by rw [move, inv_mul_cancel_right]⟩⟩, z.2 ↑(1:G))

lemma recover (z : Numbered G n) (g : G) :
    (encode z).1.val g (encode z).2 = z.2 ↑g := by
  simp only [encode, move, mul_one]

lemma fixed (z : Numbered G n) (g : G) :
    g ∈ z.1.val ↔ (encode z).1.val g (encode z).2 = (encode z).2 := by
  rw [recover]
  change _ ↔ z.2 ↑g = z.2 ↑(1:G)
  rw [z.2.apply_eq_iff_eq, eq_comm, QuotientGroup.eq, inv_one, one_mul]

lemma bijective : Function.Bijective (encode (G := G) (n := n)) := by
  constructor
  · rintro ⟨H,e⟩ ⟨J,f⟩ he
    have h : H = J := by
      apply Subtype.ext
      ext g
      rw [fixed ⟨H,e⟩ g, fixed ⟨J,f⟩ g, he]
    subst J
    have ef : e = f := by
      apply Equiv.ext
      intro a
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective a
      exact (recover ⟨H,e⟩ a).symm.trans (by rw [he]; exact recover ⟨H,f⟩ a)
    rw [ef]
  · rintro ⟨⟨ρ,tr⟩,x⟩
    let _ : MulAction G (Fin n) := MulAction.compHom _ ρ
    let H := MulAction.stabilizer G x
    let e : G ⧸ H ≃ Fin n :=
      (MulAction.orbitEquivQuotientStabilizer G x).symm.trans
        (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun y => ⟨⟨y,tr x y⟩,rfl⟩⟩)
    have ev (g : G) : e ↑g = ρ g x :=
      MulAction.orbitEquivQuotientStabilizer_symm_apply G x g
    have hi : H.index = n := (Nat.card_congr e).trans (Nat.card_fin n)
    refine ⟨⟨⟨H,hi⟩, e⟩, Prod.ext (Subtype.ext ?_) ?_⟩
    · change transport H e = ρ
      ext g y
      obtain ⟨a,rfl⟩ := tr x y
      rw [← ev,move,ev,map_mul,Perm.mul_apply,ev]
    · change e ↑(1:G) = x
      rw [ev,map_one]; rfl

/-- Allow every numbering and record which point represents the identity coset.
Restricting that point to a given label recovers the based correspondence. -/
theorem certificate (g : Fin d → G) (gen : closure (Set.range g) = ⊤)
    (hd : 1 ≤ d) (hn : 1 ≤ n) :
    Finite (Subs G n) ∧
    Nat.card (Subs G n) = Nat.card (Transitive G n) / (n-1).factorial ∧
    Nat.card (Subs G n) ≤ n * n.factorial^(d-1) ∧
    ∀ H : Subgroup G, H.index = n →
      let K := ⨅ J : Subs G n, J.val
      K ≤ H ∧ K.Characteristic ∧ K.FiniteIndex ∧ K.index ≤ n ^ Nat.card (Subs G n) := by
  classical
  let ev := fun (ρ : Transitive G n) (i : Fin d) => ρ.val (g i)
  have inj : Function.Injective ev := by
    intro ρ τ eq
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense gen
    rintro _ ⟨i,rfl⟩
    exact congrFun eq i
  have bound := Nat.card_le_card_of_injective ev inj
  rw [Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_fin] at bound
  have : Finite (Transitive G n) := Finite.of_injective ev inj
  have : Finite (Numbered G n) := Finite.of_injective encode bijective.1
  have fi (H : Subs G n) : H.val.FiniteIndex := ⟨ne_of_eq_of_ne H.2 (by omega)⟩
  let e : ∀ H : Subs G n, G ⧸ H.val ≃ Fin n := fun H => Finite.equivFinOfCardEq H.2
  have f : Finite (Subs G n) := Finite.of_surjective
    (Sigma.fst : Numbered G n → Subs G n) (fun H => ⟨⟨H,e H⟩,rfl⟩)
  let _ := Fintype.ofFinite (Subs G n)
  have count (H : Subs G n) : Nat.card (G ⧸ H.val ≃ Fin n) = n.factorial := by
    let E : (G ⧸ H.val ≃ Fin n) ≃ Perm (Fin n) :=
      Equiv.equivCongr (e H) (Equiv.refl _)
    rw [Nat.card_congr E,Nat.card_perm,Nat.card_fin]
  have eq : Nat.card (Subs G n) * (n-1).factorial = Nat.card (Transitive G n) := by
    have he := Nat.card_congr (Equiv.ofBijective encode (bijective (G := G) (n := n)))
    rw [Nat.card_prod, Nat.card_fin, Nat.card_sigma] at he
    simp only [count, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] at he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    rw [Nat.factorial_succ] at he
    simpa only [Nat.succ_sub_one, mul_assoc, mul_comm k.factorial (k+1)] using he
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← eq,Nat.mul_div_cancel _ (Nat.factorial_pos _)]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (n-1))
    rw [eq]
    apply bound.trans_eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp only [Nat.succ_sub_one,pow_succ,Nat.factorial_succ,Nat.succ_eq_add_one]
    ring
  · intro H hh K
    refine ⟨iInf_le _ (⟨H,hh⟩ : Subs G n), characteristic_iff_le_comap.mpr ?_,
      finiteIndex_iInf fi, ?_⟩
    · intro α x hx
      change α x ∈ K
      apply mem_iInf.mpr
      intro J
      have h : (J.val.comap α.toMonoidHom).index = n :=
        (J.val.index_comap_of_surjective α.surjective).trans J.2
      exact mem_iInf.mp hx (⟨_,h⟩ : Subs G n)
    · apply (index_iInf_le (fun J : Subs G n => J.val)).trans_eq
      simp only [show ∀ J : Subs G n, J.val.index = n from fun J => J.property,
        Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

end Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Actions
