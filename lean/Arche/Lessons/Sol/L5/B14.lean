import Mathlib
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.PermutationCharacter
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters

/-!
Certificates for the solutions of the mixed sheet on extensions, exercises 2 to 9.
-/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L5.B14

/-! ### Exercise 2 -/

/-- The projection `Z/12 → Z/4`, whose kernel is `{0, 4, 8}`. -/
def pr : ZMod 12 →+ ZMod 4 := (ZMod.castHom (by norm_num : 4 ∣ 12) (ZMod 4)).toAddMonoidHom

/-- The section `t^k ↦ k`. -/
def sec (x : ZMod 4) : ZMod 12 := (x.val : ZMod 12)

/-- Its factor set. -/
def fs (x y : ZMod 4) : ZMod 12 := sec x + sec y - sec (x + y)

lemma mem_ker_pr (z : ZMod 12) : z ∈ pr.ker ↔ z = 0 ∨ z = 4 ∨ z = 8 := by
  rw [AddMonoidHom.mem_ker]; revert z; decide

def homSec : ZMod 4 →+ ZMod 12 where
  toFun x := 9 * (x.val : ZMod 12)
  map_zero' := by decide
  map_add' := by decide

lemma hom_sec_unique (s' : ZMod 4 →+ ZMod 12) (h : ∀ x, pr (s' x) = x) : s' = homSec := by
  have h1 : s' 1 = 9 := by
    have a : pr (s' 1) = 1 := h 1
    have b : 4 • s' 1 = 0 := by
      rw [← map_nsmul, show (4 • (1 : ZMod 4)) = 0 by decide, map_zero]
    have key : ∀ g : ZMod 12, pr g = 1 → 4 • g = 0 → g = 9 := by decide
    exact key _ a b
  ext x
  have hx : x = x.val • (1 : ZMod 4) := by revert x; decide
  have : s' x = x.val • (9 : ZMod 12) := by
    conv_lhs => rw [hx]
    rw [map_nsmul, h1]
  rw [this]
  change _ = 9 * (x.val : ZMod 12)
  rw [nsmul_eq_mul, mul_comm]

/-- `x.grp.extensions.mixed-sheet.02.solution`. -/
theorem carry_in_z12 :
    (∀ x, pr (sec x) = x) ∧
    (∀ x y, fs x y = if 4 ≤ x.val + y.val then 4 else 0) ∧
    (∀ x y, fs x y ∈ pr.ker) ∧
    (Finset.univ.filter fun p : ZMod 4 × ZMod 4 => fs p.1 p.2 ≠ 0).card = 6 ∧
    (∃! s' : ZMod 4 →+ ZMod 12, ∀ x, pr (s' x) = x) ∧
    (∀ s' : ZMod 4 →+ ZMod 12, (∀ x, pr (s' x) = x) →
      (∀ x : ZMod 4, s' x = 9 * (x.val : ZMod 12)) ∧
      (s' 0 = 0 ∧ s' 1 = 9 ∧ s' 2 = 6 ∧ s' 3 = 3) ∧
      (s' 0 - sec 0 = 0 ∧ s' 1 - sec 1 = 8 ∧ s' 2 - sec 2 = 4 ∧ s' 3 - sec 3 = 0) ∧
      (∀ x y, (s' x - sec x) + (s' y - sec y) - (s' (x + y) - sec (x + y)) = - fs x y)) ∧
    (∃ x y, fs x y ≠ 0) ∧
    (Nat.card {H : AddSubgroup (ZMod 12) // IsCompl H pr.ker} = 1) ∧
    (∀ H : AddSubgroup (ZMod 12), IsCompl H pr.ker → ∀ z, z ∈ H ↔ z = 0 ∨ z = 3 ∨ z = 6 ∨ z = 9) ∧
    (∀ h : ZMod 4 →+ ZMod 3, h = 0) := by
  have compl_eq : ∀ H : AddSubgroup (ZMod 12), IsCompl H pr.ker → H = AddSubgroup.zmultiples 9 := by
    intro H hH
    have inter : ∀ z ∈ H, pr z = 0 → z = 0 := by
      intro z hz h0
      have : z ∈ H ⊓ pr.ker := ⟨hz, h0⟩
      rwa [hH.inf_eq_bot, AddSubgroup.mem_bot] at this
    have h1 : (1 : ZMod 12) ∈ H ⊔ pr.ker := by rw [hH.sup_eq_top]; trivial
    obtain ⟨h, hh, a, ha, e⟩ := AddSubgroup.mem_sup.mp h1
    have ph : pr h = 1 := by
      have := congrArg pr e
      rw [map_add, show pr a = 0 from ha, add_zero] at this
      rw [this]; decide
    have h4 : 4 • h = 0 := by
      refine inter _ (H.nsmul_mem hh 4) ?_
      rw [map_nsmul, ph]; decide
    have h9 : h = 9 := by
      have key : ∀ g : ZMod 12, pr g = 1 → 4 • g = 0 → g = 9 := by decide
      exact key _ ph h4
    subst h9
    apply le_antisymm
    · intro z hz
      have m : (pr z).val • (9 : ZMod 12) ∈ H := H.nsmul_mem hh _
      have key : ∀ w : ZMod 12, pr (w - (pr w).val • (9 : ZMod 12)) = 0 := by decide
      have := inter _ (H.sub_mem hz m) (key z)
      rw [sub_eq_zero] at this
      rw [this]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
    · exact AddSubgroup.zmultiples_le_of_mem hh
  have mem9 : ∀ z : ZMod 12, z ∈ AddSubgroup.zmultiples (9 : ZMod 12) ↔ z = 0 ∨ z = 3 ∨ z = 6 ∨ z = 9 := by
    intro z
    have m : ∀ w : ZMod 12, w * 9 = 0 ∨ w * 9 = 3 ∨ w * 9 = 6 ∨ w * 9 = 9 := by decide
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      rw [zsmul_eq_mul]; exact m _
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
  have compl9 : IsCompl (AddSubgroup.zmultiples (9 : ZMod 12)) pr.ker := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro z ⟨h1, h2⟩
      change z ∈ AddSubgroup.zmultiples 9 at h1
      change z ∈ pr.ker at h2
      rw [mem9] at h1
      rw [mem_ker_pr] at h2
      rw [AddSubgroup.mem_bot]
      have key : ∀ z : ZMod 12, (z = 0 ∨ z = 3 ∨ z = 6 ∨ z = 9) → (z = 0 ∨ z = 4 ∨ z = 8) → z = 0 := by
        decide
      exact key z h1 h2
    · rw [codisjoint_iff, eq_top_iff]
      intro z _
      have key : ∀ z : ZMod 12, ∃ k : Fin 4, z - (k.val • (9 : ZMod 12)) ∈ ({0, 4, 8} : Finset (ZMod 12)) := by
        decide
      obtain ⟨k, hk⟩ := key z
      refine AddSubgroup.mem_sup.mpr ⟨k.val • 9, AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _,
        z - k.val • 9, ?_, by abel⟩
      rw [mem_ker_pr]
      simpa using hk
  refine ⟨by decide, by decide, ?_, by decide, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro x y
    rw [AddMonoidHom.mem_ker]; revert x y; decide
  · exact ⟨homSec, show ∀ x, pr (homSec x) = x by decide, fun s' h => hom_sec_unique s' h⟩
  · intro s' h
    rw [hom_sec_unique s' h]
    exact ⟨fun _ => rfl, by decide, by decide, by decide⟩
  · rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((compl_eq _ a.2).trans (compl_eq _ b.2).symm)⟩, ⟨⟨_, compl9⟩⟩⟩
  · intro H hH z
    rw [compl_eq H hH]; exact mem9 z
  · intro h
    have h1 : h 1 = 0 := by
      have b : 4 • h 1 = 0 := by
        rw [← map_nsmul, show (4 • (1 : ZMod 4)) = 0 by decide, map_zero]
      have key : ∀ g : ZMod 3, 4 • g = 0 → g = 0 := by decide
      exact key _ b
    ext x
    have hx : x = x.val • (1 : ZMod 4) := by revert x; decide
    rw [hx, map_nsmul, h1]; simp

/-! ### Exercise 3 -/

abbrev C5 := Multiplicative (ZMod 5)
abbrev C4 := Multiplicative (ZMod 4)

/-- Multiplication by a unit, as an automorphism of `Z/5`. -/
def mulU : (ZMod 5)ˣ →* MulAut C5 where
  toFun u :=
    { toFun := fun x => .ofAdd ((u : ZMod 5) * x.toAdd)
      invFun := fun x => .ofAdd ((u⁻¹ : (ZMod 5)ˣ) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

def act (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1) : C4 →* MulAut C5 where
  toFun k := mulU (u ^ k.toAdd.val)
  map_one' := by simp
  map_mul' a b := by
    rw [← map_mul, ← pow_add]
    congr 1
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hu]

/-- `G(5, 4, u)`. -/
abbrev G54 (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1) := SemidirectProduct C5 C4 (act u hu)

section
variable (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1)

def A : Subgroup (G54 u hu) := (SemidirectProduct.inl : C5 →* G54 u hu).range

def gen (n : ZMod 5) : G54 u hu := ⟨.ofAdd n, .ofAdd 1⟩

lemma act_apply (k : C4) (x : C5) :
    act u hu k x = .ofAdd (((u ^ k.toAdd.val : (ZMod 5)ˣ) : ZMod 5) * x.toAdd) := rfl

lemma gen_sq (n : ZMod 5) : gen u hu n ^ 2 = ⟨.ofAdd ((1 + (u : ZMod 5)) * n), .ofAdd 2⟩ := by
  rw [pow_two]
  refine SemidirectProduct.ext ?_ ?_
  · change .ofAdd n * act u hu (.ofAdd 1) (.ofAdd n) = _
    rw [act_apply]
    change Multiplicative.ofAdd (n + ((u ^ 1 : (ZMod 5)ˣ) : ZMod 5) * n) = _
    rw [pow_one]; congr 1; ring
  · rfl

lemma gen_pow_four (n : ZMod 5) :
    gen u hu n ^ 4 = ⟨.ofAdd ((1 + (u : ZMod 5) + (u : ZMod 5) ^ 2 + (u : ZMod 5) ^ 3) * n), 1⟩ := by
  refine (pow_mul (gen u hu n) 2 2).trans ?_
  rw [gen_sq, pow_two]
  refine SemidirectProduct.ext ?_ ?_
  · change Multiplicative.ofAdd ((1 + (u : ZMod 5)) * n) * act u hu (.ofAdd 2)
      (.ofAdd ((1 + (u : ZMod 5)) * n)) = _
    rw [act_apply]
    change Multiplicative.ofAdd ((1 + (u : ZMod 5)) * n +
      ((u ^ 2 : (ZMod 5)ˣ) : ZMod 5) * ((1 + (u : ZMod 5)) * n)) = _
    rw [Units.val_pow_eq_pow_val]
    congr 1; ring
  · change (Multiplicative.ofAdd (2 : ZMod 4)) * .ofAdd 2 = 1
    decide

lemma right_pow (g : G54 u hu) (k : ℕ) : (g ^ k).right = g.right ^ k :=
  map_pow SemidirectProduct.rightHom g k

lemma mem_A (g : G54 u hu) : g ∈ A u hu ↔ g.right = 1 := by
  unfold A
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  rfl

/-- The elements which generate a complement. -/
def Good (n : ZMod 5) : Prop := gen u hu n ^ 4 = 1

lemma compl_of_good (n : ZMod 5) (h : Good u hu n) :
    Subgroup.IsComplement' (A u hu) (Subgroup.zpowers (gen u hu n)) := by
  have decomp : ∀ x ∈ Subgroup.zpowers (gen u hu n), ∃ k : Fin 4, x = gen u hu n ^ k.val := by
    intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h4 : (gen u hu n) ^ (4 : ℤ) = 1 := by exact_mod_cast h
    have nn : 0 ≤ z % 4 := Int.emod_nonneg _ (by norm_num)
    refine ⟨⟨(z % 4).toNat, by omega⟩, ?_⟩
    change _ = gen u hu n ^ (z % 4).toNat
    rw [← zpow_natCast, Int.toNat_of_nonneg nn]
    conv_lhs => rw [← Int.emod_add_mul_ediv z 4]
    rw [zpow_add, zpow_mul, h4, one_zpow, mul_one]
  have rk : ∀ k : Fin 4, (gen u hu n ^ k.val).right = .ofAdd (k.val : ZMod 4) := by
    intro k
    rw [right_pow]
    change (Multiplicative.ofAdd (1 : ZMod 4)) ^ k.val = _
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    intro x hx hz
    obtain ⟨k, rfl⟩ := decomp x hz
    rw [mem_A, rk] at hx
    have : ∀ k : Fin 4, Multiplicative.ofAdd (k.val : ZMod 4) = 1 → k.val = 0 := by decide
    rw [this k hx, pow_zero]
  · rw [Set.eq_univ_iff_forall]
    intro g
    have : ∀ a : C4, ∃ k : Fin 4, Multiplicative.ofAdd (k.val : ZMod 4) = a := by decide
    obtain ⟨k, hk⟩ := this g.right
    refine Set.mem_mul.mpr ⟨g * (gen u hu n ^ k.val)⁻¹, ?_, gen u hu n ^ k.val,
      Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _, by group⟩
    change _ ∈ A u hu
    rw [mem_A]
    change SemidirectProduct.rightHom (g * (gen u hu n ^ k.val)⁻¹) = 1
    rw [map_mul, map_inv]
    change g.right * ((gen u hu n ^ k.val).right)⁻¹ = 1
    rw [rk, hk, mul_inv_cancel]

lemma good_of_compl (H : Subgroup (G54 u hu)) (h : Subgroup.IsComplement' (A u hu) H) :
    ∃ n, Good u hu n ∧ H = Subgroup.zpowers (gen u hu n) := by
  have inj : ∀ x ∈ H, x.right = 1 → x = 1 := fun x hx hr =>
    Subgroup.disjoint_def.mp h.disjoint ((mem_A u hu x).mpr hr) hx
  have surj : ∃ x ∈ H, x.right = .ofAdd 1 := by
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, e⟩ := h.surjective (gen u hu 0)
    change a * b = gen u hu 0 at e
    refine ⟨b, hb, ?_⟩
    have := congrArg SemidirectProduct.rightHom e
    rw [map_mul] at this
    change a.right * b.right = _ at this
    rw [(mem_A u hu a).mp ha, one_mul] at this
    exact this
  obtain ⟨x, hx, hr⟩ := surj
  have xg : x = gen u hu x.left.toAdd := SemidirectProduct.ext rfl hr
  have good : Good u hu x.left.toAdd := by
    unfold Good
    rw [← xg]
    refine inj _ (H.pow_mem hx 4) ?_
    rw [right_pow, hr]; decide
  refine ⟨_, good, ?_⟩
  rw [← xg]
  apply le_antisymm
  · intro y hy
    have : ∀ a : C4, ∃ k : Fin 4, (Multiplicative.ofAdd (1 : ZMod 4)) ^ k.val = a := by decide
    obtain ⟨k, hk⟩ := this y.right
    have : y * (x ^ k.val)⁻¹ = 1 := by
      refine inj _ (H.mul_mem hy (H.inv_mem (H.pow_mem hx _))) ?_
      change SemidirectProduct.rightHom (y * (x ^ k.val)⁻¹) = 1
      rw [map_mul, map_inv, map_pow]
      change y.right * (x.right ^ k.val)⁻¹ = 1
      rw [hr, hk, mul_inv_cancel]
    rw [mul_inv_eq_one] at this
    rw [this]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · exact Subgroup.zpowers_le.mpr hx

lemma zpow_gen_inj (n m : ZMod 5) (hm : Good u hu m)
    (e : Subgroup.zpowers (gen u hu n) = Subgroup.zpowers (gen u hu m)) : n = m := by
  have c := compl_of_good u hu m hm
  have h1 : gen u hu n ∈ Subgroup.zpowers (gen u hu m) := e ▸ Subgroup.mem_zpowers _
  have h2 : gen u hu n * (gen u hu m)⁻¹ = 1 := by
    refine Subgroup.disjoint_def.mp c.disjoint ?_ (mul_mem h1 (inv_mem (Subgroup.mem_zpowers _)))
    rw [mem_A]
    change SemidirectProduct.rightHom (gen u hu n * (gen u hu m)⁻¹) = 1
    rw [map_mul, map_inv]
    exact mul_inv_cancel (Multiplicative.ofAdd (1 : ZMod 4))
  rw [mul_inv_eq_one] at h2
  exact congrArg (fun g : G54 u hu => g.left.toAdd) h2

lemma card_compl :
    Nat.card {H : Subgroup (G54 u hu) // Subgroup.IsComplement' (A u hu) H} =
      Nat.card {n : ZMod 5 // Good u hu n} := by
  refine (Nat.card_congr (Equiv.ofBijective (fun n : {n : ZMod 5 // Good u hu n} =>
    (⟨Subgroup.zpowers (gen u hu n.1), compl_of_good u hu n.1 n.2⟩ :
      {H : Subgroup (G54 u hu) // Subgroup.IsComplement' (A u hu) H})) ⟨?_, ?_⟩)).symm
  · intro n m e
    exact Subtype.ext (zpow_gen_inj u hu _ _ m.2 (congrArg Subtype.val e))
  · rintro ⟨H, h⟩
    obtain ⟨n, hn, e⟩ := good_of_compl u hu H h
    exact ⟨⟨n, hn⟩, Subtype.ext e.symm⟩

lemma conj_gen (n : ZMod 5) :
    MulAut.conj (SemidirectProduct.inl (.ofAdd n) : G54 u hu) (gen u hu 0) =
      gen u hu ((1 - (u : ZMod 5)) * n) := by
  rw [MulAut.conj_apply]
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.mul_right,
      inv_one, map_one, MulAut.one_apply, one_mul]
    change Multiplicative.ofAdd n * 1 * act u hu (.ofAdd 1) (.ofAdd n)⁻¹ = _
    rw [act_apply]
    change Multiplicative.ofAdd (n + 0 + ((u ^ 1 : (ZMod 5)ˣ) : ZMod 5) * -n) = _
    rw [pow_one]
    change _ = Multiplicative.ofAdd ((1 - (u : ZMod 5)) * n)
    congr 1; ring
  · simp [SemidirectProduct.mul_right, gen]

end

/-- `x.grp.extensions.mixed-sheet.03.solution`. -/
theorem complements_in_G54 :
    (∀ (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1), (u : ZMod 5) = 1 →
      Nat.card {H : Subgroup (G54 u hu) // Subgroup.IsComplement' (A u hu) H} = 1) ∧
    (∀ (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1), ((u : ZMod 5) = 2 ∨ (u : ZMod 5) = 4) →
      Nat.card {H : Subgroup (G54 u hu) // Subgroup.IsComplement' (A u hu) H} = 5) ∧
    (∀ (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1),
      ((u : ZMod 5) = 1 ∨ (u : ZMod 5) = 2 ∨ (u : ZMod 5) = 4) →
      (A u hu).Normal ∧ Nat.card (A u hu) = 5 ∧ Nat.card (G54 u hu) = 20 ∧
      (∃ H, Subgroup.IsComplement' (A u hu) H) ∧
      ∀ H K, Subgroup.IsComplement' (A u hu) H → Subgroup.IsComplement' (A u hu) K →
        ∃ g : G54 u hu, K = H.map (MulAut.conj g).toMonoidHom) ∧
    (∀ a : ZMod 5, a = 1 ∨ a = 2 ∨ a = 4 → ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = a ∧ u ^ 4 = 1) := by
  have good1 : ∀ (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1) (n : ZMod 5), (u : ZMod 5) = 1 →
      (Good u hu n ↔ n = 0) := by
    intro u hu n h
    unfold Good
    rw [gen_pow_four, h, SemidirectProduct.ext_iff]
    change (Multiplicative.ofAdd _ = 1 ∧ (1 : C4) = 1) ↔ _
    simp only [and_true, ofAdd_eq_one]
    revert n; decide
  have good2 : ∀ (u : (ZMod 5)ˣ) (hu : u ^ 4 = 1) (n : ZMod 5),
      ((u : ZMod 5) = 2 ∨ (u : ZMod 5) = 4) → Good u hu n := by
    intro u hu n h
    unfold Good
    rw [gen_pow_four]
    have : (1 + (u : ZMod 5) + (u : ZMod 5) ^ 2 + (u : ZMod 5) ^ 3) = 0 := by
      rcases h with h | h <;> rw [h] <;> decide
    rw [this, zero_mul]
    rfl
  refine ⟨fun u hu h => ?_, fun u hu h => ?_, fun u hu h => ?_, ?_⟩
  · rw [card_compl, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (((good1 u hu _ h).mp a.2).trans ((good1 u hu _ h).mp b.2).symm)⟩,
      ⟨⟨0, (good1 u hu 0 h).mpr rfl⟩⟩⟩
  · rw [card_compl, Nat.card_congr (Equiv.subtypeUnivEquiv fun n => good2 u hu n h), Nat.card_zmod]
  · have inj : Function.Injective (SemidirectProduct.inl : C5 →* G54 u hu) :=
      SemidirectProduct.inl_injective
    have g0 : Good u hu 0 := by
      unfold Good
      rw [gen_pow_four, mul_zero]; rfl
    refine ⟨?_, ?_, ?_, ⟨_, compl_of_good u hu 0 g0⟩, ?_⟩
    · unfold A
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      infer_instance
    · unfold A
      rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
      simp [Nat.card_eq_fintype_card]
    · rw [SemidirectProduct.card]
      simp [Nat.card_eq_fintype_card]
    · intro H K hH hK
      obtain ⟨n, hn, rfl⟩ := good_of_compl u hu H hH
      obtain ⟨m, hm, rfl⟩ := good_of_compl u hu K hK
      rcases h with h | h
      · rw [(good1 u hu n h).mp hn, (good1 u hu m h).mp hm]
        exact ⟨1, by ext; simp⟩
      · have ne : (1 - (u : ZMod 5)) ≠ 0 := by
          rcases h with h | h <;> rw [h] <;> decide
        have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
        have step : ∀ k : ZMod 5, (Subgroup.zpowers (gen u hu 0)).map
            (MulAut.conj (SemidirectProduct.inl (.ofAdd ((1 - (u : ZMod 5))⁻¹ * k)) : G54 u hu)).toMonoidHom
            = Subgroup.zpowers (gen u hu k) := by
          intro k
          rw [MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, conj_gen,
            mul_inv_cancel_left₀ ne]
        set a : G54 u hu := SemidirectProduct.inl (.ofAdd ((1 - (u : ZMod 5))⁻¹ * n))
        set b : G54 u hu := SemidirectProduct.inl (.ofAdd ((1 - (u : ZMod 5))⁻¹ * m))
        refine ⟨b * a⁻¹, ?_⟩
        rw [← step n, ← step m, Subgroup.map_map]
        congr 1
        ext x <;> simp [a, b, mul_assoc]
  · intro a ha
    have : ∀ a : ZMod 5, a = 1 ∨ a = 2 ∨ a = 4 → ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = a ∧ u ^ 4 = 1 := by
      decide
    exact this a ha

/-! ### Exercise 5 -/

open Module Representation

/-- The diagonal matrices with entries `±1` acting on `C²`. -/
def diagRep : Representation ℂ (ℤˣ × ℤˣ) (Fin 2 → ℂ) where
  toFun g :=
    { toFun := fun v i => (((if i = 0 then g.1 else g.2 : ℤˣ) : ℤ) : ℂ) * v i
      map_add' := fun v w => by ext i; simp [mul_add]
      map_smul' := fun c v => by ext i; simp [mul_left_comm] }
  map_one' := by ext v i; simp
  map_mul' g h := by
    ext v i
    by_cases hi : i = 0 <;> simp [hi, mul_assoc]

lemma diagRep_apply (g : ℤˣ × ℤˣ) (v : Fin 2 → ℂ) (i : Fin 2) :
    diagRep g v i = (((if i = 0 then g.1 else g.2 : ℤˣ) : ℤ) : ℂ) * v i := rfl

section
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- Step 1. -/
lemma step_one (z : G) (hz : z ∈ Subgroup.center G) (g : G) : ρ z ∘ₗ ρ g = ρ g ∘ₗ ρ z := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
    Subgroup.mem_center_iff.mp hz g]

/-- Steps 3 to 5: if every central element acts by a scalar, the centre is cyclic. -/
lemma cyclic_of_scalars [Finite G] [Nontrivial V] (faithful : Function.Injective ρ)
    (sc : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, ρ z = c • LinearMap.id) :
    IsCyclic (Subgroup.center G) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  choose c hc using fun z : Subgroup.center G => sc z.1 z.2
  have val : ∀ (z : Subgroup.center G) (w : V), ρ z.1 w = c z • w := fun z w => by rw [hc z]; rfl
  have uniq : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv h
  let l : Subgroup.center G →* ℂ :=
    { toFun := c
      map_one' := uniq _ _ (by rw [← val, one_smul]; simp)
      map_mul' := fun a b => uniq _ _ (by
        rw [← val, mul_smul, ← val b, ← val a, Subgroup.coe_mul, map_mul]
        rfl) }
  refine isCyclic_of_injective_ringHom l fun a b h => ?_
  have h' : c a = c b := h
  refine Subtype.ext (faithful (LinearMap.ext fun w => ?_))
  rw [val, val, h']

/-- Step 2 for an irreducible representation (Schur). -/
lemma scalar_of_irreducible [FiniteDimensional ℂ V] [IsIrreducible ρ] (z : G)
    (hz : z ∈ Subgroup.center G) : ∃ c : ℂ, ρ z = c • LinearMap.id := by
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      exact Subsingleton.elim _ _
    exact bot_ne_top this
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ z)
  let W : Subrepresentation ρ :=
    { toSubmodule := Module.End.eigenspace (ρ z) c
      apply_mem_toSubmodule := fun g w hw => by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        have := LinearMap.congr_fun (step_one ρ z hz g) w
        simp only [LinearMap.comp_apply] at this
        rw [this, hw, map_smul] }
  refine ⟨c, ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · exact absurd (congrArg Subrepresentation.toSubmodule h) hc
  · ext1 w
    have : w ∈ W.toSubmodule := by rw [h]; trivial
    exact Module.End.mem_eigenspace_iff.mp this

end

/-- `x.grp.extensions.mixed-sheet.05.solution`. -/
theorem faithful_is_not_enough :
    (Function.Injective diagRep ∧ Subgroup.center (ℤˣ × ℤˣ) = ⊤ ∧
      (¬ ∃ c : ℂ, diagRep (1, -1) = c • LinearMap.id) ∧
      (∀ g : ℤˣ × ℤˣ, g ^ 2 = 1) ∧ Nat.card (ℤˣ × ℤˣ) = 4 ∧
      ¬ IsCyclic (Subgroup.center (ℤˣ × ℤˣ))) ∧
    (∀ (G V : Type) [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [Nontrivial V] (ρ : Representation ℂ G V),
      (∀ z ∈ Subgroup.center G, ∀ g, ρ z ∘ₗ ρ g = ρ g ∘ₗ ρ z) ∧
      (Function.Injective ρ → (∀ z ∈ Subgroup.center G, ∃ c : ℂ, ρ z = c • LinearMap.id) →
        IsCyclic (Subgroup.center G)) ∧
      (Function.Injective ρ → IsIrreducible ρ → IsCyclic (Subgroup.center G)) ∧
      ((∀ z ∈ Subgroup.center G, ∃ c : ℂ, ρ z = c • LinearMap.id) →
        ∃ lam : Subgroup.center G → ℂˣ, ∀ z : Subgroup.center G,
          ρ z = (lam z : ℂ) • LinearMap.id) ∧
      (∀ lam : Subgroup.center G → ℂˣ,
        (∀ z : Subgroup.center G, ρ z = (lam z : ℂ) • LinearMap.id) →
        (∀ z z', lam (z * z') = lam z * lam z') ∧
          (Function.Injective ρ → Function.Injective lam)) ∧
      (∀ lam : Subgroup.center G →* ℂˣ, Function.Injective lam → IsCyclic (Subgroup.center G))) ∧
    (∀ (G : Type) [Group G] [Finite G], ¬ IsCyclic (Subgroup.center G) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (_ : Nontrivial V) (ρ : Representation ℂ G V), Function.Injective ρ) := by
  have cen : Subgroup.center (ℤˣ × ℤˣ) = ⊤ := by
    rw [eq_top_iff]; intro g _
    exact Subgroup.mem_center_iff.mpr fun h => mul_comm _ _
  have sq : ∀ g : ℤˣ × ℤˣ, g ^ 2 = 1 := by decide
  have card : Nat.card (ℤˣ × ℤˣ) = 4 := by simp [Nat.card_eq_fintype_card]
  refine ⟨⟨?_, cen, ?_, sq, card, ?_⟩, ?_, ?_⟩
  · intro g h e
    have key : ∀ i : Fin 2, (if i = 0 then g.1 else g.2) = (if i = 0 then h.1 else h.2) := by
      intro i
      have := congrFun (LinearMap.congr_fun e (fun _ => 1)) i
      rw [diagRep_apply, diagRep_apply, mul_one, mul_one] at this
      exact Units.ext (by exact_mod_cast this)
    exact Prod.ext (by simpa using key 0) (by simpa using key 1)
  · rintro ⟨c, hc⟩
    have a := congrFun (LinearMap.congr_fun hc (fun _ => 1)) 0
    have b := congrFun (LinearMap.congr_fun hc (fun _ => 1)) 1
    rw [diagRep_apply] at a b
    simp at a b
    rw [← a] at b
    norm_num at b
  · intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have o : orderOf g = 4 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, cen, Subgroup.card_top, card]
    have : g ^ 2 = 1 := Subtype.ext (sq g.1)
    have := orderOf_dvd_of_pow_eq_one this
    rw [o] at this
    omega
  · intro G V _ _ _ _ _ _ ρ
    have inj : Function.Injective fun c : ℂ => c • (LinearMap.id : V →ₗ[ℂ] V) := by
      intro a b e
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact smul_left_injective ℂ hv (LinearMap.congr_fun e v)
    refine ⟨fun z hz g => step_one ρ z hz g, cyclic_of_scalars ρ, fun faithful irr => ?_,
      ?_, ?_, ?_⟩
    · exact cyclic_of_scalars ρ faithful fun z hz => scalar_of_irreducible ρ z hz
    · intro h
      choose c hc using fun z : Subgroup.center G => h z z.2
      have ne : ∀ z, c z ≠ 0 := by
        intro z h0
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have e : ρ (z : G) v = 0 := by rw [hc z, h0, zero_smul]; rfl
        have := congrArg (ρ (z : G)⁻¹) e
        rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at this
        exact hv this
      exact ⟨fun z => Units.mk0 (c z) (ne z), hc⟩
    · intro lam h
      refine ⟨fun z z' => Units.ext (inj ?_), fun faithful z z' e => ?_⟩
      · show (lam (z * z') : ℂ) • LinearMap.id = ((lam z : ℂ) * (lam z' : ℂ)) • LinearMap.id
        rw [← h, Subgroup.coe_mul, map_mul, h, h]
        refine LinearMap.ext fun v => ?_
        simp [smul_smul, mul_comm]
      · exact Subtype.ext (faithful (by rw [h z, h z', e]))
    · intro lam h
      exact isCyclic_of_injective_ringHom ((Units.coeHom ℂ).comp lam)
        (Units.val_injective.comp h)
  · intro G _ _ _
    classical
    have := Fintype.ofFinite G
    refine ⟨G → ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
      Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.perm ℂ G G, fun g h e => ?_⟩
    have := LinearMap.congr_fun e (Pi.single 1 1)
    rw [Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.perm_single,
      Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared.perm_single] at this
    have := congrFun this (g • 1)
    rw [Pi.single_eq_same] at this
    by_contra ne
    have ne' : g • (1 : G) ≠ h • 1 := by simpa using ne
    rw [Pi.single_eq_of_ne ne'] at this
    exact one_ne_zero this

/-! ### Exercise 6 -/

/-- Two subgroups of the same order of a finite cyclic group are equal. -/
lemma cyclic_subgroup_unique {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (H K : Subgroup Q)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite Q
  have key : ∀ L : Subgroup Q, (L : Set Q).toFinset =
      Finset.univ.filter fun x => x ^ Nat.card L = 1 := by
    intro L
    have pos : 0 < Nat.card L := Nat.card_pos
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [Set.mem_toFinset, SetLike.mem_coe] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
      exact congrArg Subtype.val this
    · refine (IsCyclic.card_pow_eq_one_le pos).trans (le_of_eq ?_)
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      rfl
  apply SetLike.coe_injective
  rw [← Set.toFinset_inj, key H, key K, h]

lemma unique_normal_of_prime_index {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (hmin : (Nat.card G).minFac = p) (P : Sylow p G) (hP : IsCyclic P) (i : ℕ)
    (hi : i ≤ (Nat.card G).factorization p) :
    ∃! M : Subgroup G, M.Normal ∧ M.index = p ^ i := by
  have hp : p.Prime := Fact.out
  set K := (MonoidHom.transferSylow P (hP.normalizer_le_centralizer hmin)).ker with hK
  have comp : K.IsComplement' P := hP.isComplement' hmin
  have cardP : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  have Knormal : K.Normal := by rw [hK]; infer_instance
  have cyc : IsCyclic (G ⧸ K) :=
    (comp.symm.QuotientMulEquiv).isCyclic.mpr hP
  have cardQ : Nat.card (G ⧸ K) = p ^ (Nat.card G).factorization p := by
    rw [← cardP]; exact Nat.card_congr comp.symm.QuotientMulEquiv.toEquiv
  have copr : (Nat.card K).Coprime p := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
    exact MonoidHom.not_dvd_card_ker_transferSylow P (hP.normalizer_le_centralizer hmin)
  have le_of : ∀ M : Subgroup G, M.Normal → M.index = p ^ i → K ≤ M := by
    intro M _ hM x hx
    have a : orderOf (x : G ⧸ M) ∣ Nat.card K :=
      (orderOf_map_dvd (QuotientGroup.mk' M) x).trans (K.orderOf_dvd_natCard hx)
    have b : orderOf (x : G ⧸ M) ∣ p ^ i := by
      rw [← hM, Subgroup.index_eq_card]; exact orderOf_dvd_natCard _
    have : orderOf (x : G ⧸ M) = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right i copr) a b
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp this)
  have surj := QuotientGroup.mk'_surjective K
  have ex : ∃ M : Subgroup G, M.Normal ∧ M.index = p ^ i := by
    have d : p ^ ((Nat.card G).factorization p - i) ∣ Nat.card (G ⧸ K) := by
      rw [cardQ]; exact pow_dvd_pow _ (Nat.sub_le _ _)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ K)
    have og : orderOf g = p ^ (Nat.card G).factorization p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, cardQ]
    set H := Subgroup.zpowers (g ^ p ^ i)
    have cardH : Nat.card H = p ^ ((Nat.card G).factorization p - i) := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (og ▸ pow_dvd_pow _ hi), og,
        Nat.pow_div hi hp.pos]
    have idx : H.index = p ^ i := by
      have m := H.card_mul_index
      rw [cardH, cardQ] at m
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ((Nat.card G).factorization p - i)) ?_
      rw [m, ← pow_add, Nat.sub_add_cancel hi]
    have : H.Normal := ⟨fun x hx y => by
      have : y * x * y⁻¹ = x := by
        let := IsCyclic.commGroup (α := G ⧸ K)
        rw [mul_comm y x, mul_inv_cancel_right]
      rw [this]; exact hx⟩
    exact ⟨H.comap (QuotientGroup.mk' K), this.comap _, by rw [H.index_comap_of_surjective surj, idx]⟩
  obtain ⟨M, hMn, hMi⟩ := ex
  refine ⟨M, ⟨hMn, hMi⟩, fun N ⟨hNn, hNi⟩ => ?_⟩
  have le1 := le_of N hNn hNi
  have le2 := le_of M hMn hMi
  have img : ∀ L : Subgroup G, K ≤ L → L.index = p ^ i →
      (L.map (QuotientGroup.mk' K)).index = p ^ i := by
    intro L hL h
    rw [Subgroup.index_map_eq L surj (by rwa [QuotientGroup.ker_mk']), h]
  have eq : N.map (QuotientGroup.mk' K) = M.map (QuotientGroup.mk' K) := by
    refine cyclic_subgroup_unique _ _ ?_
    have a := (N.map (QuotientGroup.mk' K)).card_mul_index
    have b := (M.map (QuotientGroup.mk' K)).card_mul_index
    rw [img N le1 hNi] at a
    rw [img M le2 hMi] at b
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (a.trans b.symm)
  have back : ∀ L : Subgroup G, K ≤ L → (L.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) = L := by
    intro L hL
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hL]
  rw [← back N le1, ← back M le2, eq]

/-- `x.grp.extensions.mixed-sheet.06.solution`. -/
theorem one_normal_subgroup_of_each_index :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) → ∀ P : Sylow p G, IsCyclic P →
      ∀ a : ℕ, Nat.card P = p ^ a → ∀ i ≤ a, ∃! M : Subgroup G, M.Normal ∧ M.index = p ^ i) ∧
    (∃ H K L : Subgroup (ℤˣ × ℤˣ), H.index = 2 ∧ K.index = 2 ∧ L.index = 2 ∧
      H ≠ K ∧ H ≠ L ∧ K ≠ L) ∧
    ((∀ P : Sylow 3 (Equiv.Perm (Fin 3)), IsCyclic P) ∧
      ¬ ∃ M : Subgroup (Equiv.Perm (Fin 3)), M.Normal ∧ M.index = 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ p hp hd hmin P hP a ha i hi
    have : Fact p.Prime := ⟨hp⟩
    have ne : Nat.card G ≠ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp (h ▸ hd))
    have m : (Nat.card G).minFac = p :=
      le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
        (hmin _ (Nat.minFac_prime ne) (Nat.minFac_dvd _))
    have : a = (Nat.card G).factorization p :=
      Nat.pow_right_injective hp.two_le (ha.symm.trans P.card_eq_multiplicity)
    exact unique_normal_of_prime_index p m P hP i (this ▸ hi)
  · have idx : ∀ f : ℤˣ × ℤˣ →* ℤˣ, Function.Surjective f → f.ker.index = 2 := by
      intro f hf
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top]
      simp [Nat.card_eq_fintype_card]
    refine ⟨(MonoidHom.fst ℤˣ ℤˣ).ker, (MonoidHom.snd ℤˣ ℤˣ).ker,
      (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ).ker,
      idx _ (fun x => ⟨(x, 1), rfl⟩), idx _ (fun x => ⟨(1, x), rfl⟩),
      idx _ (fun x => ⟨(x, 1), mul_one x⟩), ?_, ?_, ?_⟩
    · intro h
      have : ((1, -1) : ℤˣ × ℤˣ) ∈ (MonoidHom.fst ℤˣ ℤˣ).ker := rfl
      rw [h, MonoidHom.mem_ker] at this
      exact absurd this (by decide)
    · intro h
      have : ((1, -1) : ℤˣ × ℤˣ) ∈ (MonoidHom.fst ℤˣ ℤˣ).ker := rfl
      rw [h, MonoidHom.mem_ker] at this
      exact absurd this (by decide)
    · intro h
      have : ((-1, 1) : ℤˣ × ℤˣ) ∈ (MonoidHom.snd ℤˣ ℤˣ).ker := rfl
      rw [h, MonoidHom.mem_ker] at this
      exact absurd this (by decide)
  · intro P
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have c : Nat.card P = 3 := by
      rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      have : (Nat.factorial 3).factorization 3 = 1 := by
        rw [show Nat.factorial 3 = 3 * 2 by rfl, Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.Prime.factorization_self (by norm_num),
          Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
      rw [this, pow_one]
    exact isCyclic_of_prime_card c
  · rintro ⟨M, hM, hi⟩
    have sq : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 → g ∈ M := by
      intro g hg
      have a : orderOf (g : Equiv.Perm (Fin 3) ⧸ M) ∣ 2 :=
        orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hg, QuotientGroup.mk_one])
      have b : orderOf (g : Equiv.Perm (Fin 3) ⧸ M) ∣ 3 := by
        have h := orderOf_dvd_natCard (g : Equiv.Perm (Fin 3) ⧸ M)
        rwa [← Subgroup.index_eq_card, hi] at h
      have : orderOf (g : Equiv.Perm (Fin 3) ⧸ M) = 1 :=
        Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 2 3) a b
      exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp this)
    have top : M = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      rintro g ⟨x, y, -, rfl⟩
      exact sq _ (by rw [pow_two]; exact Equiv.swap_mul_self x y)
    rw [top, Subgroup.index_top] at hi
    omega

/-! ### Exercise 8 -/

lemma card_centre_Q8 : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  have : ∀ g : QuaternionGroup 2, g ∈ Subgroup.center (QuaternionGroup 2) ↔
      g = .a 0 ∨ g = .a 2 := by
    intro g
    rw [Subgroup.mem_center_iff]
    revert g; decide
  rw [Fintype.card_of_subtype ({.a 0, .a 2} : Finset (QuaternionGroup 2)) (fun x => by
    rw [this]; simp)]
  rfl

lemma index_centre_prod_Q8 (C : Type*) [CommGroup C] :
    (Subgroup.center (C × QuaternionGroup 2)).index = 4 := by
  have e : Subgroup.center (C × QuaternionGroup 2) =
      (⊤ : Subgroup C).prod (Subgroup.center (QuaternionGroup 2)) := by
    ext ⟨c, q⟩
    rw [Subgroup.mem_prod, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    constructor
    · intro h
      exact ⟨trivial, fun g => congrArg Prod.snd (h (1, g))⟩
    · rintro ⟨-, h⟩ ⟨d, g⟩
      exact Prod.ext (mul_comm _ _) (h g)
  rw [e, Subgroup.index_prod, Subgroup.index_top, one_mul]
  have m := (Subgroup.center (QuaternionGroup 2)).card_mul_index
  rw [card_centre_Q8, Nat.card_eq_fintype_card (α := QuaternionGroup 2), QuaternionGroup.card] at m
  omega

lemma Q8_pow_four : ∀ q : QuaternionGroup 2, q ^ 4 = 1 := by decide

lemma Q8_noncomm : ¬ ∀ a b : QuaternionGroup 2, a * b = b * a := by decide

/-- The fourth power map on `C × Q8`, for `C` commutative. -/
def fourth (C : Type*) [CommGroup C] : C × QuaternionGroup 2 →* C × QuaternionGroup 2 :=
  (MonoidHom.inl C (QuaternionGroup 2)).comp
    ((powMonoidHom 4).comp (MonoidHom.fst C (QuaternionGroup 2)))

lemma fourth_apply (C : Type*) [CommGroup C] (g : C × QuaternionGroup 2) :
    fourth C g = g ^ 4 := by
  refine Prod.ext rfl ?_
  change 1 = g.2 ^ 4
  rw [Q8_pow_four]

/-- `x.grp.extensions.mixed-sheet.08.solution`. -/
theorem fourth_power_on_products :
    (let G := Multiplicative ℤ × QuaternionGroup 2;
      (¬ ∀ a b : G, a * b = b * a) ∧ (Subgroup.center G).index = 4 ∧
      ∃ f : G →* G, (∀ g, f g = g ^ 4) ∧ ¬ Function.Injective f ∧ f ≠ 1 ∧
        f.ker = (⊥ : Subgroup (Multiplicative ℤ)).prod ⊤) ∧
    (let G := Multiplicative (ZMod 3) × QuaternionGroup 2;
      Finite G ∧ (¬ ∀ a b : G, a * b = b * a) ∧ (Subgroup.center G).index = 4 ∧
      ∃ f : G →* G, (∀ g, f g = g ^ 4) ∧ (∀ g : G, f g = (g.1, 1)) ∧ ¬ Function.Injective f ∧
        f ≠ 1 ∧ Nat.card f.range = 3 ∧ f.ker = (⊥ : Subgroup (Multiplicative (ZMod 3))).prod ⊤) ∧
    (∀ (G : Type*) [Group G], (∀ (k : ℕ) (g : G), g ^ (k * Monoid.exponent G + 1) = g) ∧
      ((∀ g h : G, (g * h) ^ 2 = g ^ 2 * h ^ 2) → ∀ g h : G, h * g = g * h)) := by
  have nc : ∀ (C : Type) [CommGroup C], ¬ ∀ a b : C × QuaternionGroup 2, a * b = b * a := by
    intro C _ h
    exact Q8_noncomm fun a b => congrArg Prod.snd (h (1, a) (1, b))
  have ni : ∀ (C : Type) [CommGroup C], ¬ Function.Injective (fourth C) := by
    intro C _ h
    have : ((1, .xa 0) : C × QuaternionGroup 2) = 1 := h (by
      rw [map_one]
      change ((1 : C) ^ 4, (1 : QuaternionGroup 2)) = 1
      rw [one_pow]; rfl)
    have h2 : (QuaternionGroup.xa 0 : QuaternionGroup 2) = 1 := congrArg Prod.snd this
    exact absurd h2 (by decide)
  refine ⟨⟨nc _, index_centre_prod_Q8 _, fourth _, fourth_apply _, ni _, ?_, ?_⟩,
    ⟨inferInstance, nc _, index_centre_prod_Q8 _, fourth _, fourth_apply _, ?_, ni _, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg Prod.fst (DFunLike.congr_fun h (.ofAdd 1, 1))
    change (Multiplicative.ofAdd (1 : ℤ)) ^ 4 = 1 at this
    rw [← ofAdd_nsmul, ofAdd_eq_one] at this
    simp at this
  · ext ⟨c, q⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_prod, Subgroup.mem_bot]
    change (c ^ 4, (1 : QuaternionGroup 2)) = 1 ↔ _
    rw [Prod.mk_eq_one]
    simp only [Subgroup.mem_top, and_true]
    exact pow_eq_one_iff_left (by norm_num)
  · intro g
    refine Prod.ext ?_ rfl
    change g.1 ^ 4 = g.1
    have : ∀ c : Multiplicative (ZMod 3), c ^ 4 = c := by decide
    exact this _
  · intro h
    have := congrArg Prod.fst (DFunLike.congr_fun h (.ofAdd 1, 1))
    change (Multiplicative.ofAdd (1 : ZMod 3)) ^ 4 = 1 at this
    exact absurd this (by decide)
  · have cube : ∀ c : Multiplicative (ZMod 3), c ^ 4 = c := by decide
    have r : (fourth (Multiplicative (ZMod 3))).range =
        (MonoidHom.inl (Multiplicative (ZMod 3)) (QuaternionGroup 2)).range := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨g, rfl⟩
        exact ⟨g.1 ^ 4, rfl⟩
      · rintro _ ⟨c, rfl⟩
        refine ⟨(c, 1), ?_⟩
        change (c ^ 4, (1 : QuaternionGroup 2)) = (c, 1)
        rw [cube]
    rw [r, ← Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.inl (Multiplicative (ZMod 3))
      (QuaternionGroup 2)) fun a b h => congrArg Prod.fst h).toEquiv]
    simp [Nat.card_eq_fintype_card]
  · ext ⟨c, q⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_prod, Subgroup.mem_bot]
    change (c ^ 4, (1 : QuaternionGroup 2)) = 1 ↔ _
    rw [Prod.mk_eq_one]
    simp only [Subgroup.mem_top, and_true]
    have : ∀ c : Multiplicative (ZMod 3), c ^ 4 = c := by decide
    rw [this]
  · intro G _
    refine ⟨fun k g => ?_, fun h g k => ?_⟩
    · rw [pow_succ, mul_comm, pow_mul, Monoid.pow_exponent_eq_one, one_pow, one_mul]
    · have := h g k
      rw [pow_two, pow_two, pow_two, mul_assoc, mul_assoc] at this
      have := mul_left_cancel this
      rw [← mul_assoc, ← mul_assoc] at this
      exact mul_right_cancel this

/-! ### Exercise 9 -/

abbrev C7 := Multiplicative (ZMod 7)
abbrev C3 := Multiplicative (ZMod 3)

def u7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

def mul7 : (ZMod 7)ˣ →* MulAut C7 where
  toFun u :=
    { toFun := fun x => .ofAdd ((u : ZMod 7) * x.toAdd)
      invFun := fun x => .ofAdd ((u⁻¹ : (ZMod 7)ˣ) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

def act7 : C3 →* MulAut C7 where
  toFun k := mul7 (u7 ^ k.toAdd.val)
  map_one' := by simp
  map_mul' a b := by
    have h : u7 ^ 3 = 1 := by decide
    rw [← map_mul, ← pow_add]
    congr 1
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ h]

/-- `G(7, 3, 2)`. -/
abbrev G21 := SemidirectProduct C7 C3 act7

lemma G21_noncomm : ¬ ∀ a b : G21, a * b = b * a := by
  intro h
  have := congrArg (fun g : G21 => g.left.toAdd)
    (h (SemidirectProduct.inl (.ofAdd 1)) (SemidirectProduct.inr (.ofAdd 1)))
  change (1 : ZMod 7) + 1 * 0 = 0 + 2 * 1 at this
  exact absurd this (by decide)

/-- A normal Sylow subgroup of a normal subgroup is normal. -/
lemma normal_of_sylow_of_normal {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (P : Sylow p H) [(P : Subgroup H).Normal]
    (idx : ¬ p ∣ H.index) : ∃ S : Sylow p G, (S : Subgroup G).Normal := by
  have : (P : Subgroup H).Characteristic := P.characteristic_of_normal inferInstance
  have hn : ((P : Subgroup H).map H.subtype).Normal := inferInstance
  have pg : IsPGroup p ((P : Subgroup H).map H.subtype) := P.isPGroup.map _
  have ni : ¬ p ∣ ((P : Subgroup H).map H.subtype).index := by
    rw [Subgroup.index_map_subtype]
    exact Nat.Prime.not_dvd_mul Fact.out P.not_dvd_index idx
  exact ⟨pg.toSylow ni, hn⟩

section
variable {G : Type*} [Group G] [Finite G]

lemma sylow_seven_normal (hG : Nat.card G = 210) : ∃ S : Sylow 7 G, (S : Subgroup G).Normal := by
  have sf : Squarefree (210 : ℕ) := by
    rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num, Nat.squarefree_mul (by decide),
      Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
    exact ⟨⟨⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩,
      (by norm_num : Nat.Prime 5).squarefree⟩, (by norm_num : Nat.Prime 7).squarefree⟩
  have zg : IsZGroup G := IsZGroup.of_squarefree (hG ▸ sf)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set D := commutator G with hD
  have cyc : IsCyclic D := IsZGroup.isCyclic_commutator G
  by_cases h7 : 7 ∣ Nat.card D
  · obtain ⟨P⟩ : Nonempty (Sylow 7 D) := inferInstance
    have : (P : Subgroup D).Normal := by
      let := IsCyclic.commGroup (α := D)
      infer_instance
    refine normal_of_sylow_of_normal 7 D P fun h => ?_
    have : 7 * 7 ∣ 210 := by
      rw [← hG, ← D.card_mul_index]; exact mul_dvd_mul h7 h
    omega
  · have comm : IsMulCommutative (G ⧸ D) := by
      exact ⟨⟨fun a b => mul_comm (G := Group.Abelianization G) a b⟩⟩
    have cop := (zg.coprime_commutator_index)
    have i7 : 7 ∣ D.index := by
      have : 7 ∣ Nat.card D * D.index := by rw [D.card_mul_index, hG]; norm_num
      exact ((Nat.Prime.dvd_mul (by norm_num)).mp this).resolve_left h7
    -- an element of order 7
    have : 7 ∣ Nat.card G := by rw [hG]; norm_num
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 this
    set C := Subgroup.zpowers c
    have cardC : Nat.card C = 7 := by rw [Nat.card_zpowers, hc]
    have dvd105 : Nat.card D ∣ 105 := by
      have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      obtain ⟨Q⟩ : Nonempty (Sylow 2 G) := inferInstance
      have m : (Nat.card G).minFac = 2 := by rw [hG]; norm_num
      have hQ : IsCyclic Q := inferInstance
      set K := (MonoidHom.transferSylow Q (hQ.normalizer_le_centralizer m)).ker with hK
      have comp : K.IsComplement' Q := hQ.isComplement' m
      have : K.Normal := by rw [hK]; infer_instance
      have cQ : Nat.card Q = 2 := by
        rw [Q.card_eq_multiplicity, hG, show (210 : ℕ) = 2 * 105 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
          Nat.Prime.factorization_self (by norm_num), Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
        norm_num
      have le : D ≤ K := by
        have : IsCyclic (G ⧸ K) := (comp.symm.QuotientMulEquiv).isCyclic.mpr hQ
        rw [hD]
        let := IsCyclic.commGroup (α := G ⧸ K)
        have := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' K)
        rwa [QuotientGroup.ker_mk'] at this
      have cK : Nat.card K = 105 := by
        have := comp.card_mul_card
        rw [cQ, hG] at this
        omega
      exact cK ▸ Subgroup.card_dvd_of_le le
    have dvd15 : Nat.card D ∣ 15 := by
      have : (Nat.card D).Coprime 7 :=
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7).symm
      exact this.dvd_of_dvd_mul_right (show Nat.card D ∣ 15 * 7 from dvd105)
    have tot : (Nat.card D).totient ∣ 8 := by
      have := Nat.totient_dvd_of_dvd dvd15
      rwa [show Nat.totient 15 = 8 by decide] at this
    -- c commutes with the derived subgroup
    have DN : D.Normal := inferInstanceAs (commutator G).Normal
    have central : ∀ d ∈ D, c * d = d * c := by
      intro d hd
      set f : MulAut D := MulAut.conjNormal (H := D) c with hf
      have a : f ^ 7 = 1 := by
        rw [hf, ← map_pow, ← hc, pow_orderOf_eq_one, map_one]
      have b : f ^ 8 = 1 := by
        obtain ⟨k, hk⟩ := tot
        have : f ^ (Nat.card D).totient = 1 := by
          rw [← cyc.card_mulAut]; exact pow_card_eq_one'
        rw [hk, pow_mul, this, one_pow]
      have : f = 1 := by
        rw [show (8 : ℕ) = 7 + 1 by norm_num, pow_succ, a, one_mul] at b
        exact b
      have := congrArg (fun g : MulAut D => ((g ⟨d, hd⟩ : D) : G)) this
      change c * d * c⁻¹ = d at this
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this
    set H := C ⊔ D with hH
    have HN : H.Normal := by
      have e : H = (C.map (QuotientGroup.mk' D)).comap (QuotientGroup.mk' D) := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
      have : (C.map (QuotientGroup.mk' D)).Normal := ⟨fun x hx y => by
        rw [show y * x * y⁻¹ = x by rw [comm.is_comm.comm y x, mul_inv_cancel_right]]; exact hx⟩
      rw [e]; exact this.comap _
    have cardH : Nat.card H ∣ 7 * Nat.card D := by
      have : Nat.card H * 1 = Nat.card H := mul_one _
      have rel : D.relIndex H = D.relIndex C := by rw [hH, Subgroup.relIndex_sup_right]
      have m := Subgroup.card_mul_index (D.subgroupOf H)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : D ≤ H)).toEquiv] at m
      change Nat.card D * D.relIndex H = Nat.card H at m
      rw [← m, rel, mul_comm]
      exact mul_dvd_mul (cardC ▸ Subgroup.relIndex_dvd_card D C) dvd_rfl
    have CH : C ≤ H := le_sup_left
    have CnormH : (C.subgroupOf H).Normal := by
      refine (Subgroup.normal_subgroupOf_iff_le_normalizer CH).mpr (sup_le Subgroup.le_normalizer ?_)
      intro d hd
      have dc : d * c * d⁻¹ = c := by rw [← central d hd, mul_inv_cancel_right]
      have cd : d⁻¹ * c * d = c := by rw [mul_assoc, central d hd, inv_mul_cancel_left]
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        rw [← conj_zpow, dc]; exact hx
      · intro hx
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx
        have : x = d⁻¹ * (d * x * d⁻¹) * d := by group
        rw [this, ← hn]
        have e : d⁻¹ * c ^ n * d = c ^ n := by
          have := conj_zpow (a := d⁻¹) (b := c) (i := n)
          rw [inv_inv] at this
          rw [← this, cd]
        rw [e]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
    have card7 : Nat.card (C.subgroupOf H) = 7 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe CH).toEquiv, cardC]
    have not49 : ¬ 7 ∣ (C.subgroupOf H).index := by
      intro h
      have m := (C.subgroupOf H).card_mul_index
      rw [card7] at m
      have : 7 * 7 ∣ 7 * Nat.card D := (m ▸ mul_dvd_mul_left 7 h).trans cardH
      exact h7 (Nat.dvd_of_mul_dvd_mul_left (by norm_num) this)
    have pg : IsPGroup 7 (C.subgroupOf H) := IsPGroup.of_card (n := 1) (by rw [card7, pow_one])
    let P : Sylow 7 H := pg.toSylow not49
    have : (P : Subgroup H).Normal := CnormH
    refine normal_of_sylow_of_normal 7 H P fun h => ?_
    have h7H : 7 ∣ Nat.card H := cardC ▸ Subgroup.card_dvd_of_le CH
    have : 7 * 7 ∣ 210 := by
      rw [← hG, ← H.card_mul_index]; exact mul_dvd_mul h7H h
    omega

lemma unique_index_two (hG : Nat.card G = 210) : ∃! M : Subgroup G, M.index = 2 := by
  have sf : Squarefree (210 : ℕ) := by
    rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num, Nat.squarefree_mul (by decide),
      Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
    exact ⟨⟨⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩,
      (by norm_num : Nat.Prime 5).squarefree⟩, (by norm_num : Nat.Prime 7).squarefree⟩
  have zg : IsZGroup G := IsZGroup.of_squarefree (hG ▸ sf)
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨Q⟩ : Nonempty (Sylow 2 G) := inferInstance
  have m : (Nat.card G).minFac = 2 := by rw [hG]; norm_num
  have i1 : 1 ≤ (Nat.card G).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) (by rw [hG]; norm_num)).mp
      (by rw [hG]; norm_num)
  obtain ⟨M, ⟨-, hM⟩, u⟩ := unique_normal_of_prime_index 2 m Q inferInstance 1 i1
  rw [pow_one] at hM
  exact ⟨M, hM, fun N hN => u N ⟨Subgroup.normal_of_index_eq_two hN, by rw [pow_one]; exact hN⟩⟩

end

/-- `x.grp.extensions.mixed-sheet.09.solution`. -/
theorem groups_of_order_210 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 210 →
      Group.IsSolvable G ∧ (∃! M : Subgroup G, M.index = 2) ∧
      (∀ S : Sylow 7 G, (S : Subgroup G).Normal)) ∧
    (let G := Multiplicative (ZMod 10) × G21;
      Nat.card G = 210 ∧ ∃ M : Subgroup G, M.index = 2 ∧ ¬ IsCyclic M) := by
  refine ⟨fun G _ _ hG => ⟨?_, unique_index_two hG, fun S => ?_⟩, ?_, ?_⟩
  · have sf : Squarefree (210 : ℕ) := by
      rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by norm_num, Nat.squarefree_mul (by decide),
        Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
      exact ⟨⟨⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩,
        (by norm_num : Nat.Prime 5).squarefree⟩, (by norm_num : Nat.Prime 7).squarefree⟩
    have zg : IsZGroup G := IsZGroup.of_squarefree (hG ▸ sf)
    infer_instance
  · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    obtain ⟨T, hT⟩ := sylow_seven_normal hG
    have := Sylow.unique_of_normal T hT
    rw [Subsingleton.elim S T]; exact hT
  · rw [Nat.card_prod, SemidirectProduct.card]
    simp [Nat.card_eq_fintype_card]
  · let f : Multiplicative (ZMod 10) × G21 →* Multiplicative (ZMod 2) :=
      (AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2)).toAddMonoidHom).comp
        (MonoidHom.fst _ _)
    have surj : Function.Surjective f := by
      intro x
      have : ∀ x : Multiplicative (ZMod 2), ∃ y : Multiplicative (ZMod 10),
          Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 10) (ZMod 2) y.toAdd) = x := by decide
      obtain ⟨y, hy⟩ := this x
      exact ⟨(y, 1), hy⟩
    refine ⟨f.ker, ?_, fun h => G21_noncomm fun a b => ?_⟩
    · rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr surj, Subgroup.card_top]
      simp [Nat.card_eq_fintype_card]
    · have mem : ∀ a : G21, ((1, a) : Multiplicative (ZMod 10) × G21) ∈ f.ker := by
        intro a
        rw [MonoidHom.mem_ker]
        change f (1, a) = 1
        simp [f]
      let := IsCyclic.commGroup (α := f.ker)
      exact congrArg (fun x : f.ker => x.1.2) (mul_comm (⟨_, mem a⟩ : f.ker) ⟨_, mem b⟩)

/-! ### Exercise 4 -/

open Arche.Lessons.GroupProofs.ExtensionsCharacters2 in
set_option maxHeartbeats 1000000 in
/-- `x.grp.extensions.mixed-sheet.04.solution`. -/
theorem order_twentyone (G : Type*) [Group G] [Fintype G] (hG : Nat.card G = 21)
    (nc : ¬ ∀ a b : G, a * b = b * a) :
    (commutator G).index = 3 ∧ Nat.card (commutator G) = 7 ∧ Subgroup.center G = ⊥ ∧
    (∃ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
      (∀ j, IsIrreducible (τ j)) ∧ (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) ∧
      ∀ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ →
        ∃ j, Nonempty (σ.Equiv (τ j))) ∧
    (∀ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
      (∀ j, IsIrreducible (τ j)) → (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) →
      (∀ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ →
        ∃ j, Nonempty (σ.Equiv (τ j))) →
      r = 5 ∧ Finset.univ.val.map d = {1, 1, 1, 3, 3}) ∧
    Nat.card (ConjClasses G) = 5 ∧
    (∀ [Fintype (ConjClasses G)], (Finset.univ : Finset (ConjClasses G)).val.map
      (fun c => Nat.card c.carrier) = {1, 3, 3, 7, 7}) := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
  have cP : Nat.card P = 7 := by
    rw [P.card_eq_multiplicity, hG, show (21 : ℕ) = 7 * 3 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_self (by norm_num), Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    norm_num
  have iP : (P : Subgroup G).index = 3 := by
    have m := (P : Subgroup G).card_mul_index
    rw [show Nat.card (P : Subgroup G) = 7 from cP, hG] at m
    omega
  have Pn : (P : Subgroup G).Normal := by
    have a : Nat.card (Sylow 7 G) ∣ 3 := iP ▸ P.card_dvd_index
    have b : Nat.card (Sylow 7 G) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 G
    have one : Nat.card (Sylow 7 G) = 1 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp a with h | h
      · exact h
      · rw [h] at b; exact absurd b (by decide)
    have : Subsingleton (Sylow 7 G) := (Nat.card_eq_one_iff_unique.mp one).1
    exact Sylow.normal_of_subsingleton P
  have cQ : Nat.card (G ⧸ (P : Subgroup G)) = 3 := iP
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have cyc : IsCyclic (G ⧸ (P : Subgroup G)) := isCyclic_of_prime_card cQ
  have le : commutator G ≤ (P : Subgroup G) := by
    let := IsCyclic.commGroup (α := G ⧸ (P : Subgroup G))
    have := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' (P : Subgroup G))
    rwa [QuotientGroup.ker_mk'] at this
  have ne : commutator G ≠ ⊥ := by
    intro h
    refine nc fun a b => ?_
    have := Subgroup.commutator_mem_commutator (H₁ := (⊤ : Subgroup G)) (H₂ := ⊤)
      (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [← commutator_def] at this
    rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  have eqP : commutator G = (P : Subgroup G) := by
    refine Subgroup.eq_of_le_of_card_ge le ?_
    have d : Nat.card (commutator G) ∣ 7 := cP ▸ Subgroup.card_dvd_of_le le
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp d with h | h
    · exact absurd (Subgroup.card_eq_one.mp h) ne
    · rw [h]; exact cP.le
  have iC : (commutator G).index = 3 := eqP ▸ iP
  have cC : Nat.card (commutator G) = 7 := by rw [eqP]; exact cP
  have Z : Subgroup.center G = ⊥ := by
    have d : Nat.card (Subgroup.center G) ∣ 21 := hG ▸ Subgroup.card_subgroup_dvd_card _
    have not : ∀ p : ℕ, p.Prime → (Subgroup.center G).index ≠ p := by
      intro p hp h
      have : Fact p.Prime := ⟨hp⟩
      have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card h
      exact nc fun a b => (isMulCommutative_of_isCyclic_quotient_center_self (G := G)).is_comm.comm a b
    have m := (Subgroup.center G).card_mul_index
    rw [hG] at m
    have le21 : Nat.card (Subgroup.center G) ≤ 21 := Nat.le_of_dvd (by norm_num) d
    have h1 : Nat.card (Subgroup.center G) = 1 := by
      have cases : ∀ k < 22, k ∣ 21 → k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 21 := by decide
      rcases cases _ (by omega) d with h | h | h | h
      · exact h
      · rw [h] at m; exact absurd (by omega : (Subgroup.center G).index = 7) (not 7 (by norm_num))
      · rw [h] at m; exact absurd (by omega : (Subgroup.center G).index = 3) (not 3 (by norm_num))
      · have top : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h, hG])
        refine absurd (fun a b => ?_) nc
        have : b ∈ Subgroup.center G := top ▸ Subgroup.mem_top b
        exact Subgroup.mem_center_iff.mp this a
    exact Subgroup.card_eq_one.mp h1
  have degrees : ∀ (r : ℕ) (d : Fin r → ℕ) (τ : ∀ j, Representation ℂ G (Fin (d j) → ℂ)),
      (∀ j, IsIrreducible (τ j)) → (∀ i j, Nonempty ((τ i).Equiv (τ j)) → i = j) →
      (∀ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), IsIrreducible σ →
        ∃ j, Nonempty (σ.Equiv (τ j))) →
      r = 5 ∧ Finset.univ.val.map d = {1, 1, 1, 3, 3} := by
    intro r d τ irr sep all
    have fr (j) : Module.finrank ℂ (Fin (d j) → ℂ) = d j := finrank_fin_fun ℂ
    have sum : ∑ j, d j ^ 2 = 21 := by
      have h := ((PermutationCharacter.permutation_character.{_, 0, 0, 0} G).2.2.2.1
        (fun j => Fin (d j) → ℂ) τ irr sep all).1
      simp only [fr] at h
      rw [h, ← Nat.card_eq_fintype_card, hG]
    have pos (j) : d j ≠ 0 := by
      intro h
      have := irr j
      have : Subsingleton (Fin (d j) → ℂ) := by rw [h]; infer_instance
      have e : (⊥ : Subrepresentation (τ j)) = ⊤ := by
        apply Subrepresentation.toSubmodule_injective
        exact Subsingleton.elim _ _
      exact bot_ne_top e
    have ones : (Finset.univ.filter fun j => d j = 1).card = 3 := by
      have dg (j) (h : d j = 1) : LinearCharacters.DegreeOne (τ j).character := by
        obtain ⟨l, hl⟩ := LinearCharacters.given (by rw [fr, h]) (τ j)
        exact (LinearCharacters.degreeOne_iff _).mpr ⟨l, funext fun g => (hl g).1⟩
      let f : {j // d j = 1} → {χ : G → ℂ // LinearCharacters.DegreeOne χ} :=
        fun j => ⟨(τ j.1).character, dg j.1 j.2⟩
      have bij : Function.Bijective f := by
        constructor
        · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
          have h' : (τ i).character = (τ j).character := congrArg Subtype.val h
          exact Subtype.ext (sep i j ((LinearCharacters.iso_iff (by rw [fr, hi]) (by rw [fr, hj])
            (τ i) (τ j)).mpr h'))
        · rintro ⟨χ, hχ⟩
          obtain ⟨l, rfl⟩ := (LinearCharacters.degreeOne_iff χ).mp hχ
          let σ : Representation ℂ G (Fin 1 → ℂ) :=
            { toFun := fun g => (l g : ℂ) • LinearMap.id
              map_one' := by rw [map_one, Units.val_one, one_smul]; rfl
              map_mul' := fun a b => by
                ext v i
                simp [mul_left_comm, mul_assoc] }
          have one : Module.finrank ℂ (Fin 1 → ℂ) = 1 := finrank_fin_fun ℂ
          obtain ⟨j, ⟨e⟩⟩ := all 1 σ (Shared.irreducible_of_line one σ)
          have hd : d j = 1 := by
            rw [← fr j, ← e.toLinearEquiv.finrank_eq, one]
          refine ⟨⟨j, hd⟩, Subtype.ext ?_⟩
          change (τ j).character = fun g => (l g : ℂ)
          rw [← Representation.char_iso e]
          funext g
          unfold Representation.character
          change LinearMap.trace ℂ (Fin 1 → ℂ) ((l g : ℂ) • LinearMap.id) = _
          rw [map_smul, LinearMap.trace_id, one, Nat.cast_one, smul_eq_mul, mul_one]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.ofBijective f bij),
        LinearCharacters.count, iC]
    have bound (j) : d j ≤ 4 := by
      have : d j ^ 2 ≤ 21 := sum ▸ Finset.single_le_sum (f := fun j => d j ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      nlinarith
    have split : ∑ j, d j ^ 2 = ∑ v ∈ ({1, 2, 3, 4} : Finset ℕ),
        (Finset.univ.filter fun j => d j = v).card * v ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := d) (t := ({1, 2, 3, 4} : Finset ℕ)) (fun j _ => by
        have := bound j
        have := pos j
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => v ^ 2) (fun j hj => by rw [(Finset.mem_filter.mp hj).2]),
        Finset.sum_const, smul_eq_mul]
    rw [sum] at split
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ones] at split
    have c3 : (Finset.univ.filter fun j => d j = 3).card = 2 := by omega
    have c2 : (Finset.univ.filter fun j => d j = 2).card = 0 := by omega
    have c4 : (Finset.univ.filter fun j => d j = 4).card = 0 := by omega
    have m : Finset.univ.val.map d = {1, 1, 1, 3, 3} := by
      ext v
      have cnt : Multiset.count v (Finset.univ.val.map d) =
          (Finset.univ.filter fun j => d j = v).card := by
        rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
        congr 1
        exact Multiset.filter_congr fun _ _ => eq_comm
      rw [cnt]
      by_cases h : v ≤ 4
      · interval_cases v
        · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => pos j)]; rfl
        · rw [ones]; rfl
        · rw [c2]; rfl
        · rw [c3]; rfl
        · rw [c4]; rfl
      · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => by
          have := bound j; omega)]
        symm
        refine Multiset.count_eq_zero.mpr fun hv => ?_
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hv
        omega
    refine ⟨?_, m⟩
    have := congrArg Multiset.card m
    simpa using this
  have exist := (PermutationCharacter.permutation_character.{_, 0, 0, 0} G).2.2.2.2
  -- the classes
  have size : ∀ x : G, Nat.card (ConjClasses.mk x).carrier =
      (Subgroup.centralizer ({x} : Set G)).index := by
    intro x
    have e : (ConjClasses.mk x).carrier = MulAction.orbit (ConjAct G) x := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        ConjAct.mem_orbit_conjAct]
    rw [e, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x),
      ← Subgroup.index, ConjAct.stabilizer_eq_centralizer]
    rfl
  have notall : ∀ x : G, x ≠ 1 → Nat.card (Subgroup.centralizer ({x} : Set G)) ≠ 21 := by
    intro x hx h
    have top : Subgroup.centralizer ({x} : Set G) = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h, hG])
    have : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => by
      have : g ∈ Subgroup.centralizer ({x} : Set G) := top ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_singleton_iff.mp this)
    rw [Z, Subgroup.mem_bot] at this
    exact hx this
  have cases : ∀ k < 22, k ∣ 21 → k = 1 ∨ k = 3 ∨ k = 7 ∨ k = 21 := by decide
  have zdvd : ∀ x : G, orderOf x ∣ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    intro x
    refine Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have cdvd : ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) ∣ 21 := fun x =>
    hG ▸ Subgroup.card_subgroup_dvd_card _
  have inP : ∀ x : G, x ≠ 1 → x ∈ (P : Subgroup G) → Nat.card (ConjClasses.mk x).carrier = 3 := by
    intro x hx hm
    have le7 : (P : Subgroup G) ≤ Subgroup.centralizer ({x} : Set G) := by
      intro y hy
      have : IsCyclic P := isCyclic_of_prime_card cP
      let := IsCyclic.commGroup (α := P)
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact congrArg Subtype.val (mul_comm (⟨y, hy⟩ : P) ⟨x, hm⟩)
    have d7 : 7 ∣ Nat.card (Subgroup.centralizer ({x} : Set G)) := cP ▸ Subgroup.card_dvd_of_le le7
    have c7 : Nat.card (Subgroup.centralizer ({x} : Set G)) = 7 := by
      have := Nat.le_of_dvd (by norm_num) (cdvd x)
      rcases cases _ (by omega) (cdvd x) with h | h | h | h
      · rw [h] at d7; omega
      · rw [h] at d7; omega
      · exact h
      · exact absurd h (notall x hx)
    have m := (Subgroup.centralizer ({x} : Set G)).card_mul_index
    rw [c7, hG] at m
    rw [size]; omega
  have outP : ∀ x : G, x ∉ (P : Subgroup G) → Nat.card (ConjClasses.mk x).carrier = 7 := by
    intro x hm
    have hx : x ≠ 1 := fun h => hm (h ▸ one_mem _)
    have o21 : orderOf x ∣ 21 := hG ▸ orderOf_dvd_natCard x
    have o1 : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
    have o7 : ¬ orderOf x ∣ 7 := by
      intro h
      have a : orderOf (x : G ⧸ (P : Subgroup G)) ∣ 7 :=
        (orderOf_map_dvd (QuotientGroup.mk' (P : Subgroup G)) x).trans h
      have b : orderOf (x : G ⧸ (P : Subgroup G)) ∣ 3 := cQ ▸ orderOf_dvd_natCard _
      have : orderOf (x : G ⧸ (P : Subgroup G)) = 1 :=
        Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 7 3) a b
      exact hm ((QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp this))
    have o3 : orderOf x = 3 := by
      have := Nat.le_of_dvd (by norm_num) o21
      rcases cases _ (by omega) o21 with h | h | h | h
      · exact absurd h o1
      · exact h
      · exact absurd (h ▸ dvd_rfl) o7
      · have : IsCyclic G := isCyclic_of_orderOf_eq_card x (h.trans hG.symm)
        let := IsCyclic.commGroup (α := G)
        exact absurd (fun a b : G => mul_comm a b) nc
    have c3 : Nat.card (Subgroup.centralizer ({x} : Set G)) = 3 := by
      have d3 := o3 ▸ zdvd x
      have := Nat.le_of_dvd (by norm_num) (cdvd x)
      rcases cases _ (by omega) (cdvd x) with h | h | h | h
      · rw [h] at d3; omega
      · exact h
      · rw [h] at d3; omega
      · exact absurd h (notall x hx)
    have m := (Subgroup.centralizer ({x} : Set G)).card_mul_index
    rw [c3, hG] at m
    rw [size]; omega
  have one : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    rw [size]
    have : Subgroup.centralizer ({1} : Set G) = ⊤ := by
      rw [eq_top_iff]; intro g _
      exact Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right g)
    rw [this, Subgroup.index_top]
  have classes : ∀ [Fintype (ConjClasses G)], (Finset.univ : Finset (ConjClasses G)).val.map
      (fun c => Nat.card c.carrier) = {1, 3, 3, 7, 7} := by
    intro _
    have count : ∀ k : ℕ, (Finset.univ.filter fun x : G =>
        Nat.card (ConjClasses.mk x).carrier = k).card =
        (Finset.univ.filter fun c : ConjClasses G => Nat.card c.carrier = k).card * k := by
      intro k
      rw [Finset.card_eq_sum_card_fiberwise (f := ConjClasses.mk)
        (t := Finset.univ.filter fun c : ConjClasses G => Nat.card c.carrier = k)
        (fun x hx => by simpa using hx), Finset.sum_congr rfl (g := fun _ => k), Finset.sum_const,
        smul_eq_mul]
      intro c hc
      have hk : Nat.card c.carrier = k := (Finset.mem_filter.mp hc).2
      conv_rhs => rw [← hk]
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        ConjClasses.mem_carrier_iff_mk_eq]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
    have val : ∀ x : G, Nat.card (ConjClasses.mk x).carrier =
        if x = 1 then 1 else if x ∈ (P : Subgroup G) then 3 else 7 := by
      intro x
      split_ifs with h1 h2
      · rw [h1]; exact one
      · exact inP x h1 h2
      · exact outP x h2
    have s1 : (Finset.univ.filter fun x : G => Nat.card (ConjClasses.mk x).carrier = 1) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, val]
      split_ifs with h1 h2 <;> simp [h1]
    have cardP : (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G)).card = 7 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact cP
    have s3 : (Finset.univ.filter fun x : G => Nat.card (ConjClasses.mk x).carrier = 3) =
        (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G)).erase 1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, val]
      split_ifs with h1 h2
      · simp [h1]
      · simp [h1, h2]
      · simp [h2]
    have s7 : (Finset.univ.filter fun x : G => Nat.card (ConjClasses.mk x).carrier = 7) =
        Finset.univ \ (Finset.univ.filter fun x : G => x ∈ (P : Subgroup G)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, val]
      split_ifs with h1 h2
      · simp [h1]
      · simp [h2]
      · simp [h2]
    have n1 := count 1
    have n3 := count 3
    have n7 := count 7
    rw [s1, Finset.card_singleton, mul_one] at n1
    rw [s3, Finset.card_erase_of_mem (by simp), cardP] at n3
    rw [s7, Finset.card_sdiff_of_subset (Finset.subset_univ _), cardP, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hG] at n7
    ext k
    have cnt : Multiset.count k ((Finset.univ : Finset (ConjClasses G)).val.map
        (fun c => Nat.card c.carrier)) =
        (Finset.univ.filter fun c : ConjClasses G => Nat.card c.carrier = k).card := by
      rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun _ _ => eq_comm
    rw [cnt]
    by_cases h1 : k = 1
    · subst h1; rw [← n1]; rfl
    by_cases h3 : k = 3
    · subst h3
      rw [show (Finset.univ.filter fun c : ConjClasses G => Nat.card c.carrier = 3).card = 2 by omega]
      rfl
    by_cases h7 : k = 7
    · subst h7
      rw [show (Finset.univ.filter fun c : ConjClasses G => Nat.card c.carrier = 7).card = 2 by omega]
      rfl
    have z : (Finset.univ.filter fun c : ConjClasses G => Nat.card c.carrier = k) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun c _ h => ?_
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
      rw [val] at h
      split_ifs at h <;> omega
    rw [z, Finset.card_empty]
    symm
    refine Multiset.count_eq_zero.mpr fun hv => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hv
    omega
  refine ⟨iC, cC, Z, exist, degrees, ?_, classes⟩
  have := Fintype.ofFinite (ConjClasses G)
  have := congrArg Multiset.card (classes)
  rw [Multiset.card_map] at this
  rw [Nat.card_eq_fintype_card]
  simpa using this

/-! ### Exercise 7 -/

section
variable {G A ι : Type*} [Group G] [CommGroup A] [Fintype ι] (H : Subgroup G) [H.FiniteIndex]

/-- The transfer computed from a transversal `t` with `g tᵢ = t_{σ i} hᵢ`. -/
lemma transfer_of_family (ϕ : H →* A) (t : ι → G)
    (bij : Function.Bijective fun i => (t i : G ⧸ H)) (g : G) (σ : ι → ι) (h : ι → H)
    (e : ∀ i, g * t i = t (σ i) * h i) : MonoidHom.transfer ϕ g = ∏ i, ϕ (h i) := by
  classical
  let E : ι ≃ G ⧸ H := Equiv.ofBijective _ bij
  let f : G ⧸ H → G := fun q => t (E.symm q)
  have hf : ∀ q, (f q : G ⧸ H) = q := fun q => E.apply_symm_apply q
  let T : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have rep : ∀ q, ((T.2.leftQuotientEquiv q : T.1) : G) = f q :=
    fun q => Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  let : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_def ϕ T g]
  simp only [Subgroup.leftTransversals.diff]
  have fE : ∀ i, f (E i) = t i := fun i => congrArg t (E.symm_apply_apply i)
  have act : ∀ i, g • E i = E (σ i) := by
    intro i
    change ((g * t i : G) : G ⧸ H) = (t (σ i) : G ⧸ H)
    rw [e i, QuotientGroup.mk_mul_of_mem _ (h i).2]
  symm
  refine Eq.trans ?_ (Equiv.prod_comp (E.trans (MulAction.toPerm g)) _)
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  apply Subtype.ext
  change (h i : G) = ((T.2.leftQuotientEquiv (g • E i) : T.1) : G)⁻¹ *
    (((g • T).2.leftQuotientEquiv (g • E i) : (g • T).1) : G)
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, inv_smul_smul, rep, rep, smul_eq_mul, fE, act, fE,
    e i, inv_mul_cancel_left]

end

abbrev D6 := DihedralGroup 6

open DihedralGroup

/-- `{e, r³, s, r³s}`. -/
def P6 : Subgroup D6 where
  carrier := {x | x ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6)}
  one_mem' := by change (1 : D6) ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6); decide
  mul_mem' := by
    intro a b ha hb
    have key : ∀ a ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6), ∀ b ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6),
        a * b ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) := by decide
    exact key a ha b hb
  inv_mem' := by
    intro a ha
    have key : ∀ a ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6),
        a⁻¹ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) := by decide
    exact key a ha

instance : DecidablePred (· ∈ P6) := fun x =>
  inferInstanceAs (Decidable (x ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6)))

instance : CommGroup P6 :=
  { (inferInstance : Group P6) with mul_comm := by decide }

/-- `⟨r⟩`. -/
def R6 : Subgroup D6 where
  carrier := {x | ∃ i, x = r i}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, r_mul_r i j⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, inv_r i⟩

instance : DecidablePred (· ∈ R6) := fun x => inferInstanceAs (Decidable (∃ i, x = r i))

instance : CommGroup R6 :=
  { (inferInstance : Group R6) with mul_comm := by decide }

noncomputable def V : D6 →* P6 := MonoidHom.transfer (MonoidHom.id P6)
noncomputable def W : D6 →* R6 := MonoidHom.transfer (MonoidHom.id R6)

lemma bij_of {H : Subgroup D6} [DecidablePred (· ∈ H)] {n : ℕ} (t : Fin n → D6)
    (inj : ∀ i j, (t i)⁻¹ * t j ∈ H → i = j) (sur : ∀ g, ∃ i, (t i)⁻¹ * g ∈ H) :
    Function.Bijective fun i => (t i : D6 ⧸ H) := by
  constructor
  · intro i j h
    exact inj i j (QuotientGroup.eq.mp h)
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, hi⟩ := sur g
    exact ⟨i, QuotientGroup.eq.mpr hi⟩

lemma bijP : Function.Bijective fun i => ((![r 0, r 1, r 2] : Fin 3 → D6) i : D6 ⧸ P6) :=
  bij_of _ (by decide) (by decide)

lemma bijR : Function.Bijective fun i => ((![r 0, sr 0] : Fin 2 → D6) i : D6 ⧸ R6) :=
  bij_of _ (by decide) (by decide)

lemma V_r : (V (r 1) : D6) = r 3 := by
  let h : Fin 3 → P6 := ![⟨r 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩,
    ⟨r 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩,
    ⟨r 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩]
  unfold V
  rw [transfer_of_family P6 (MonoidHom.id P6) _ bijP (r 1) ![1, 2, 0] h (by decide),
    Fin.prod_univ_three]
  decide

lemma V_s : (V (sr 0) : D6) = sr 0 := by
  let h : Fin 3 → P6 := ![⟨sr 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩,
    ⟨sr 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩,
    ⟨sr 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩]
  unfold V
  rw [transfer_of_family P6 (MonoidHom.id P6) _ bijP (sr 0) ![0, 2, 1] h (by decide),
    Fin.prod_univ_three]
  decide

lemma W_r : W (r 1) = 1 := by
  let h : Fin 2 → R6 := ![⟨r 1, 1, rfl⟩, ⟨r 5, 5, rfl⟩]
  unfold W
  rw [transfer_of_family R6 (MonoidHom.id R6) _ bijR (r 1) ![0, 1] h (by decide), Fin.prod_univ_two]
  decide

lemma W_s : W (sr 0) = 1 := by
  let h : Fin 2 → R6 := ![⟨r 0, 0, rfl⟩, ⟨r 0, 0, rfl⟩]
  unfold W
  rw [transfer_of_family R6 (MonoidHom.id R6) _ bijR (sr 0) ![1, 0] h (by decide), Fin.prod_univ_two]
  decide

lemma form (g : D6) : (∃ k : ℕ, k < 6 ∧ g = r 1 ^ k) ∨ (∃ k : ℕ, k < 6 ∧ g = sr 0 * r 1 ^ k) := by
  have : ∀ g : D6, (∃ k : Fin 6, g = r 1 ^ k.val) ∨ (∃ k : Fin 6, g = sr 0 * r 1 ^ k.val) := by
    decide
  rcases this g with ⟨k, h⟩ | ⟨k, h⟩
  · exact Or.inl ⟨k.val, k.isLt, h⟩
  · exact Or.inr ⟨k.val, k.isLt, h⟩

/-- `x.grp.extensions.mixed-sheet.07.solution`. -/
theorem transfers_of_D6 :
    (V (r 1) : D6) = r 3 ∧ (V (sr 0) : D6) = sr 0 ∧
    (∀ i j : ℕ, (V (r 1 ^ i * sr 0 ^ j) : D6) = r 1 ^ (3 * i) * sr 0 ^ j) ∧
    Function.Surjective V ∧ Nat.card V.range = 4 ∧
    (V.ker = Subgroup.zpowers (r 2 : D6)) ∧ Nat.card V.ker = 3 ∧
    (∀ x : P6, V x = x ^ 3) ∧
    W (r 1) = 1 ∧ W (sr 0) = 1 ∧ W = 1 ∧
    (¬ ∀ g : D6, (W g : D6) = g ^ 2) := by
  have hr : V (r 1) = ⟨r 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ :=
    Subtype.ext V_r
  have hs : V (sr 0) = ⟨sr 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ :=
    Subtype.ext V_s
  have surj : Function.Surjective V := by
    intro x
    have key : ∀ x : P6, ∃ i : Fin 2, ∃ j : Fin 2,
        x = ⟨r 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ ^ i.val *
          ⟨sr 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ ^ j.val := by decide
    obtain ⟨i, j, h⟩ := key x
    exact ⟨r 1 ^ i.val * sr 0 ^ j.val, by rw [map_mul, map_pow, map_pow, hr, hs, h]⟩
  have rng : Nat.card V.range = 4 := by
    rw [MonoidHom.range_eq_top.mpr surj, Subgroup.card_top, Nat.card_eq_fintype_card]
    rfl
  have ker : V.ker = Subgroup.zpowers (r 2 : D6) := by
    have mem : ∀ g : D6, g ∈ Subgroup.zpowers (r 2 : D6) ↔ g = 1 ∨ g = r 2 ∨ g = r 4 := by
      intro g
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨n, rfl⟩
        have h3 : (r 2 : D6) ^ 3 = 1 := by decide
        rw [pow_eq_pow_mod n h3]
        have : ∀ m < 3, (r 2 : D6) ^ m = 1 ∨ (r 2 : D6) ^ m = r 2 ∨ (r 2 : D6) ^ m = r 4 := by decide
        exact this _ (Nat.mod_lt _ (by norm_num))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, pow_zero _⟩
        · exact ⟨1, pow_one _⟩
        · exact ⟨2, by decide⟩
    ext g
    rw [MonoidHom.mem_ker, mem]
    rcases form g with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · rw [map_pow, hr]
      revert hk; revert k; decide
    · rw [map_mul, map_pow, hr, hs]
      revert hk; revert k; decide
  have W1 : W = 1 := by
    ext g
    rcases form g with ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩
    · rw [map_pow, W_r, one_pow]; rfl
    · rw [map_mul, map_pow, W_r, W_s, one_pow, one_mul]; rfl
  refine ⟨V_r, V_s, fun i j => ?_, surj, rng, ker, ?_, ?_, W_r, W_s, W1, fun h => ?_⟩
  · rw [map_mul, map_pow, map_pow, hr, hs, pow_mul]
    have : (r 1 : D6) ^ 3 = r 3 := by decide
    rw [this]; rfl
  · rw [ker, Nat.card_zpowers, orderOf_eq_iff (by norm_num)]
    decide
  · intro x
    have key : ∀ x : P6, x = ⟨r 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ ∨
        x = ⟨r 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ ∨
        x = ⟨sr 0, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ ∨
        x = ⟨sr 3, show _ ∈ ({r 0, r 3, sr 0, sr 3} : Finset D6) by decide⟩ := by decide
    have e1 : (r 3 : D6) = r 1 ^ 3 := by decide
    have e2 : (sr 3 : D6) = sr 0 * r 1 ^ 3 := by decide
    rcases key x with rfl | rfl | rfl | rfl
    · change V (1 : D6) = _
      rw [map_one]; decide
    · change V (r 3 : D6) = _
      have : V (r 3) = V (r 1) ^ 3 := by rw [← map_pow, ← e1]
      rw [this, hr]
    · change V (sr 0 : D6) = _
      rw [hs]; decide
    · change V (sr 3 : D6) = _
      have : V (sr 3) = V (sr 0) * V (r 1) ^ 3 := by rw [← map_pow, ← map_mul, ← e2]
      rw [this, hr, hs]; decide
  · have := h (r 1)
    rw [W_r] at this
    exact absurd this (by decide)

end Arche.Lessons.Sol.L5.B14
