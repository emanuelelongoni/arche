import Mathlib

namespace Arche.Lessons.Astra.NilpotentCentralSeries1.Characteristic

open Subgroup Equiv
variable {G H : Type*} [Group G] [Group H]

/-- Index i for the lower series denotes γ_(i+1). -/
abbrev lower (G : Type*) [Group G] := (⊤ : Subgroup G).lowerCentralSeries

lemma words (f : G →* H) (i : ℕ) :
    (lower G i).map f ≤ lower H i ∧
    (Function.Surjective f → (lower G i).map f = lower H i) := by
  induction i with
  | zero => exact ⟨le_top,fun hf => by simp [lower,Subgroup.map_top,f.range_eq_top_of_surjective hf]⟩
  | succ i ih =>
    unfold lower at *
    rw [lowerCentralSeries_succ,lowerCentralSeries_succ,map_commutator]
    exact ⟨commutator_mono ih.1 le_top,fun hf => by rw [ih.2 hf,Subgroup.map_top,f.range_eq_top_of_surjective hf]⟩

lemma centres (f : G →* H) (hf : Function.Surjective f) (i : ℕ) :
    (upperCentralSeries G i).map f ≤ upperCentralSeries H i := by
  induction i with
  | zero => simp [upperCentralSeries_zero]
  | succ i ih =>
    rintro _ ⟨x,hx,rfl⟩
    apply mem_upperCentralSeries_succ_iff.mpr
    intro h
    obtain ⟨g,rfl⟩ := hf h
    exact ih ⟨_,mem_upperCentralSeries_succ_iff.mp hx g,map_commutatorElement f x g⟩

lemma image (K N : Subgroup G) [N.Normal] :
    (K ⊔ N).map (QuotientGroup.mk' N) = K.map (QuotientGroup.mk' N) := by
  have e : N.map (QuotientGroup.mk' N) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  rw [Subgroup.map_sup,e,sup_bot_eq]

abbrev S := Perm (Fin 3)
abbrev P := Multiplicative ℤ × S

lemma trivial : center S = ⊥ := by
  apply bot_unique
  intro g hg
  rw [mem_bot]
  have commute (x a b : Fin 3) : swap a b (g x) = g (swap a b x) :=
    DFunLike.congr_fun (mem_center_iff.mp hg (swap a b)) x
  ext i : 1
  change g i = i
  fin_cases i
  · have c := commute 0 1 2
    rw [swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide)] at c
    generalize g 0 = y at c ⊢
    fin_cases y <;> decide +revert
  · have c := commute 1 0 2
    rw [swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide)] at c
    generalize g 1 = y at c ⊢
    fin_cases y <;> decide +revert
  · have c := commute 2 0 1
    rw [swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide)] at c
    generalize g 2 = y at c ⊢
    fin_cases y <;> decide +revert

def project : P →* P := MonoidHom.mk'
  (fun x => (1,(swap (0 : Fin 3) 1) ^ x.1.toAdd)) (by
    intro x y
    simp [zpow_add])

lemma not_invariant :
    ¬ Function.Surjective project ∧
    ¬ (upperCentralSeries P 1).map project ≤ upperCentralSeries P 1 := by
  let z : P := (Multiplicative.ofAdd 1,1)
  have hz : z ∈ center P := mem_center_iff.mpr fun x => Prod.ext (mul_comm x.1 z.1)
    (by change x.2 * (1:S) = 1*x.2; simp)
  have bad : ¬ (upperCentralSeries P 1).map project ≤ upperCentralSeries P 1 := by
    rw [upperCentralSeries_one]
    intro h
    have inS : swap (0:Fin 3) 1 ∈ center S := by
      apply mem_center_iff.mpr
      intro g
      have e := mem_center_iff.mp (h ⟨z,hz,rfl⟩) (1,g)
      simpa [project,z] using congrArg Prod.snd e
    rw [trivial,mem_bot] at inS
    exact (by decide : swap (0:Fin 3) 1 ≠ 1) inS
  exact ⟨fun h => bad (centres project h 1),bad⟩

lemma strict :
    Function.Surjective (Perm.sign : S →* ℤˣ) ∧
    (upperCentralSeries S 1).map Perm.sign < upperCentralSeries ℤˣ 1 := by
  refine ⟨Perm.sign_surjective _,?_⟩
  rw [upperCentralSeries_one,upperCentralSeries_one,trivial,Subgroup.map_bot,
    center_eq_top_iff.mpr inferInstance]
  exact lt_of_le_of_ne bot_le fun e => (by decide : (-1:ℤˣ) ≠ 1)
    (mem_bot.mp (show (-1:ℤˣ) ∈ (⊥ : Subgroup ℤˣ) by rw [e]; exact mem_top _))

theorem certificate (f : G →* H) (i : ℕ) (N : Subgroup G) [N.Normal] :
    (lower G i).map f ≤ lower H i ∧
    (Function.Surjective f → (lower G i).map f = lower H i) ∧
    (∀ g : G →* G, (lower G i).map g ≤ lower G i) ∧
    (lower G i).Characteristic ∧
    (Function.Surjective f → (upperCentralSeries G i).map f ≤ upperCentralSeries H i) ∧
    (upperCentralSeries G i).Characteristic ∧
    lower (G ⧸ N) i = (lower G i ⊔ N).map (QuotientGroup.mk' N) ∧
    (upperCentralSeries G i ⊔ N).map (QuotientGroup.mk' N) ≤ upperCentralSeries (G ⧸ N) i ∧
    (¬ Function.Surjective project ∧
      ¬ (upperCentralSeries P 1).map project ≤ upperCentralSeries P 1) ∧
    (Function.Surjective (Perm.sign : S →* ℤˣ) ∧
      (upperCentralSeries S 1).map Perm.sign < upperCentralSeries ℤˣ 1) := by
  refine ⟨(words f i).1,(words f i).2,fun g => (words g i).1,
    characteristic_iff_map_le.mpr (fun e => (words e.toMonoidHom i).1),
    fun hf => centres f hf i,characteristic_iff_map_le.mpr
      (fun e => centres e.toMonoidHom e.surjective i),?_,?_,not_invariant,strict⟩
  · rw [image]
    exact ((words _ i).2 (QuotientGroup.mk'_surjective N)).symm
  · rw [image]
    exact centres _ (QuotientGroup.mk'_surjective N) i

end Arche.Lessons.Astra.NilpotentCentralSeries1.Characteristic
