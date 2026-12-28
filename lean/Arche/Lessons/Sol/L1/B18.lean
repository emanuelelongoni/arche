import Mathlib

/-! Certificates for solutions of exercises on first consequences and generated subgroups. -/

namespace Arche.Lessons.Sol.L1.B18

/-- x.grp.foundations.first-consequences.09.solution -/
theorem first09 :
    (∃ s t : Function.End ℕ, t * s = 1 ∧ ¬ ∃ u : Function.End ℕ, s * u = 1) ∧
    (∀ (M : Type) [Monoid M] [Finite M] (a b : M), b * a = 1 → a * b = 1) ∧
    (∀ (M : Type*) [Monoid M], (∀ a : M, ∃ b, a * b = 1) → ∀ a : M, ∃ b, a * b = 1 ∧ b * a = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun n : ℕ => n + 1, fun n : ℕ => n - 1, ?_, ?_⟩
    · funext n
      change n + 1 - 1 = n
      omega
    · rintro ⟨u, hu⟩
      have h : u 0 + 1 = 0 := congrFun hu 0
      omega
  · intro M _ _ a b h
    have inj : Function.Injective (fun x : M => a * x) := by
      intro x y hxy
      have := congrArg (b * ·) hxy
      simpa [← mul_assoc, h] using this
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective inj 1
    have hc' : a * c = 1 := hc
    have : c = b := by
      calc c = (b * a) * c := by rw [h, one_mul]
        _ = b := by rw [mul_assoc, hc', mul_one]
    rwa [this] at hc'
  · intro M _ h a
    obtain ⟨b, hb⟩ := h a
    obtain ⟨c, hc⟩ := h b
    have : a = c := by
      calc a = a * (b * c) := by rw [hc, mul_one]
        _ = c := by rw [← mul_assoc, hb, one_mul]
    exact ⟨b, hb, by rw [this]; exact hc⟩

/-- x.grp.foundations.first-consequences.10.solution -/
theorem first10 :
    (∀ (G : Type*) [Group G] (a b c d f : G), [1, a, b, c, d, f].Nodup →
      (∀ x : G, x ∈ [1, a, b, c, d, f]) →
      a * a = b → a * b = 1 → c * c = 1 → c * a = d → a * c = f →
      (a * a = b ∧ a * b = 1 ∧ a * c = f ∧ a * d = c ∧ a * f = d) ∧
      (b * a = 1 ∧ b * b = a ∧ b * c = d ∧ b * d = f ∧ b * f = c) ∧
      (c * a = d ∧ c * b = f ∧ c * c = 1 ∧ c * d = a ∧ c * f = b) ∧
      (d * a = f ∧ d * b = c ∧ d * c = b ∧ d * d = 1 ∧ d * f = a) ∧
      (f * a = c ∧ f * b = d ∧ f * c = a ∧ f * d = b ∧ f * f = 1)) ∧
    (∃ a b c d f : Equiv.Perm (Fin 3), [1, a, b, c, d, f].Nodup ∧
      (∀ x, x ∈ [1, a, b, c, d, f]) ∧
      a * a = b ∧ a * b = 1 ∧ c * c = 1 ∧ c * a = d ∧ a * c = f) ∧
    (∀ (S : Type*) [Semigroup S] (a c d f : S), c * c = a → c * a = d → a * c = f → d = f) ∧
    (∃ m : Fin 6 → Fin 6 → Fin 6, (∀ x, m 0 x = x ∧ m x 0 = x) ∧
      (∀ x, Function.Bijective (m x)) ∧ (∀ y, Function.Bijective (fun x => m x y)) ∧
      m 3 3 = 1 ∧ m 3 1 = 4 ∧ m 1 3 = 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ a b c d f hn hall haa hab hcc hca hac
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    obtain ⟨⟨h1a, h1b, h1c, h1d, h1f⟩, ⟨hAb, hAc, hAd, hAf⟩, ⟨hbc, hbd, hbf⟩, ⟨hcd, hcf⟩, hdf⟩ := hn
    subst haa hca hac
    have a3 : a * (a * a) = 1 := hab
    have key : c * (a * c) = a * a := by
      have h := hall (c * (a * c))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h
      · exfalso
        have : c * (c * (a * c)) = c * 1 := by rw [h]
        rw [← mul_assoc, hcc, one_mul, mul_one] at this
        exact h1a (mul_right_cancel (by rw [one_mul, this]))
      · exfalso
        have : c * (c * (a * c)) = c * a := by rw [h]
        rw [← mul_assoc, hcc, one_mul] at this
        exact hdf this.symm
      · exact h
      · exfalso
        have h' : a * c = 1 := mul_left_cancel (h.trans (mul_one c).symm)
        exact h1f h'.symm
      · exfalso
        have h' : a * c = a := mul_left_cancel h
        exact h1c (mul_left_cancel (a := a) (by rw [mul_one, h']))
      · exfalso
        have h' : c * (a * c) = 1 * (a * c) := by rw [one_mul]; exact h
        exact h1c (mul_right_cancel h').symm
    have cc' : ∀ x : G, c * (c * x) = x := fun x => by rw [← mul_assoc, hcc, one_mul]
    have a3' : ∀ x : G, a * (a * (a * x)) = x := fun x => by
      rw [← mul_assoc a a x, ← mul_assoc a (a * a) x, a3, one_mul]
    have key' : ∀ x : G, c * (a * (c * x)) = a * (a * x) := fun x => by
      have := congrArg (· * x) key
      simpa only [mul_assoc] using this
    have ca : c * (a * a) = a * c := by rw [← key, cc']
    have ca' : ∀ x : G, c * (a * (a * x)) = a * (c * x) := fun x => by
      have := congrArg (· * x) ca
      simpa only [mul_assoc] using this
    have aca : a * (c * a) = c := by rw [← ca' a, a3, mul_one]
    have aca' : ∀ x : G, a * (c * (a * x)) = c * x := fun x => by
      have := congrArg (· * x) aca
      simpa only [mul_assoc] using this
    have aac : a * (a * c) = c * a := by
      conv_lhs => rw [← aca]
      exact a3' _
    have aac' : ∀ x : G, a * (a * (c * x)) = c * (a * x) := fun x => by
      have := congrArg (· * x) aac
      simpa only [mul_assoc] using this
    refine ⟨⟨rfl, hab, rfl, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, hcc, ?_, key⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [mul_assoc, a3, a3', hcc, cc', key, key', ca, ca', aca, aca', aac, aac', mul_one]
  · refine ⟨finRotate 3, finRotate 3 * finRotate 3, Equiv.swap 0 1,
      Equiv.swap 0 1 * finRotate 3, finRotate 3 * Equiv.swap 0 1, ?_⟩
    decide
  · intro S _ a c d f h1 h2 h3
    rw [← h2, ← h3, ← h1, mul_assoc]
  · refine ⟨fun x y => (![![0,1,2,3,4,5], ![1,0,3,5,2,4], ![2,3,0,4,5,1], ![3,4,5,1,0,2],
      ![4,5,1,2,3,0], ![5,2,4,0,1,3]] : Fin 6 → Fin 6 → Fin 6) x y, ?_⟩
    decide

/-- x.grp.foundations.first-consequences.11.solution -/
theorem first11 :
    (∀ (S : Type*) [Semigroup S] [Finite S] [Nonempty S],
      (∀ a x y : S, a * x = a * y → x = y) → (∀ a x y : S, x * a = y * a → x = y) →
      ∃ e : S, (∀ x, e * x = x ∧ x * e = x) ∧ ∀ x, ∃ y, x * y = e ∧ y * x = e) ∧
    (∀ (X : Type*) (P : Set (Equiv.Perm X)), P.Finite → P.Nonempty →
      (∀ f ∈ P, ∀ g ∈ P, f * g ∈ P) → (1 : Equiv.Perm X) ∈ P ∧ ∀ f ∈ P, f⁻¹ ∈ P) ∧
    ((∀ a x y : Bool, (fun _ q => q : Bool → Bool → Bool) a x = (fun _ q => q : Bool → Bool → Bool) a y → x = y) ∧
      (∀ x y z : Bool, (fun _ q => q : Bool → Bool → Bool) ((fun _ q => q : Bool → Bool → Bool) x y) z
        = (fun _ q => q : Bool → Bool → Bool) x ((fun _ q => q : Bool → Bool → Bool) y z)) ∧
      (∀ a y : Bool, ∃ x : Bool, (fun _ q => q : Bool → Bool → Bool) a x = y) ∧
      ¬ ∃ e : Bool, ∀ x : Bool, (fun _ q => q : Bool → Bool → Bool) x e = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S _ _ _ hl hr
    have surjl : ∀ a : S, Function.Surjective (a * ·) := fun a =>
      Finite.surjective_of_injective (fun x y h => hl a x y h)
    have surjr : ∀ a : S, Function.Surjective (· * a) := fun a =>
      Finite.surjective_of_injective (fun x y h => hr a x y h)
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := surjr a a
    have he' : e * a = a := he
    have left : ∀ x, e * x = x := by
      intro x
      obtain ⟨u, hu⟩ := surjl a x
      have hu' : a * u = x := hu
      rw [← hu', ← mul_assoc, he']
    have right : ∀ x, x * e = x := by
      intro x
      apply hr x
      rw [mul_assoc, left]
    refine ⟨e, fun x => ⟨left x, right x⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := surjl x e
    have hy' : x * y = e := hy
    refine ⟨y, hy', ?_⟩
    apply hl x
    rw [← mul_assoc, hy', left, right]
  · intro X P hfin hne hmul
    have hpow : ∀ f ∈ P, ∀ n : ℕ, f ^ (n + 1) ∈ P := by
      intro f hf n
      induction n with
      | zero => simpa using hf
      | succ n ih => rw [pow_succ]; exact hmul _ ih _ hf
    have hinv : ∀ f ∈ P, (1 : Equiv.Perm X) ∈ P ∧ f⁻¹ ∈ P := by
      intro f hf
      have : Set.Finite (Set.range (fun n : ℕ => f ^ (n + 1))) :=
        hfin.subset (by rintro _ ⟨n, rfl⟩; exact hpow f hf n)
      have hni : ¬ Function.Injective (fun n : ℕ => f ^ (n + 1)) := fun h =>
        Set.infinite_range_of_injective h this
      obtain ⟨i, j, hij, hne'⟩ := Function.not_injective_iff.mp hni
      have key : ∃ k : ℕ, 0 < k ∧ f ^ k = 1 := by
        rcases lt_or_gt_of_ne hne' with h | h
        · refine ⟨j - i, by omega, ?_⟩
          have e1 : f ^ (j + 1) = f ^ (j - i) * f ^ (i + 1) := by
            rw [← pow_add]; congr 1; omega
          have hij' : f ^ (i + 1) = f ^ (j + 1) := hij
          exact mul_right_cancel (b := f ^ (i + 1)) (by rw [one_mul, ← e1, hij'])
        · refine ⟨i - j, by omega, ?_⟩
          have e1 : f ^ (i + 1) = f ^ (i - j) * f ^ (j + 1) := by
            rw [← pow_add]; congr 1; omega
          have hij' : f ^ (i + 1) = f ^ (j + 1) := hij
          exact mul_right_cancel (b := f ^ (j + 1)) (by rw [one_mul, ← e1, hij'])
      obtain ⟨k, hk, hk1⟩ := key
      have h1 : (1 : Equiv.Perm X) ∈ P := by
        have := hpow f hf (k - 1)
        rwa [Nat.sub_add_cancel hk, hk1] at this
      refine ⟨h1, ?_⟩
      have hfinv : f⁻¹ = f ^ (2 * k - 1) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ', Nat.sub_add_cancel (by omega), mul_comm, pow_mul, hk1, one_pow]
      rw [hfinv]
      have := hpow f hf (2 * k - 2)
      rwa [show 2 * k - 2 + 1 = 2 * k - 1 by omega] at this
    obtain ⟨f, hf⟩ := hne
    exact ⟨(hinv f hf).1, fun g hg => (hinv g hg).2⟩
  · refine ⟨fun _ _ _ h => h, fun _ _ _ => rfl, fun _ y => ⟨y, rfl⟩, ?_⟩
    rintro ⟨e, he⟩
    have h1 := he false
    have h2 := he true
    simp only at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2

/-- x.grp.foundations.first-consequences.12.solution -/
theorem first12 :
    (∀ (G : Type*) [Group G] (a b : G) (m n : ℤ), a ^ 2 = 1 → a * b ^ m * a = b ^ n →
      b ^ (n ^ 2 - m ^ 2) = 1 ∧ (n ^ 2 ≠ m ^ 2 → n ^ 2 - m ^ 2 ≠ 0) ∧ (m = 0 → b ^ n = 1)) ∧
    ((2 : ℤ) ^ 2 - 1 ^ 2 = 3 ∧ ∃ a b : Equiv.Perm (Fin 3),
      a ^ 2 = 1 ∧ a * b * a = b ^ 2 ∧ b ≠ 1 ∧ b ^ 3 = 1) ∧
    ((3 : ℤ) ^ 2 - 2 ^ 2 = 5 ∧ ∃ a b : DihedralGroup 5,
      a ^ 2 = 1 ∧ a * b ^ 2 * a = b ^ 3 ∧ b ≠ 1 ∧ orderOf b = 5) ∧
    ((∀ m : ℤ, (-m) ^ 2 - m ^ 2 = 0) ∧ ∀ k : ℕ, ∃ a b : DihedralGroup k,
      a ^ 2 = 1 ∧ (∀ m : ℤ, a * b ^ m * a = b ^ (-m)) ∧ orderOf b = k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ a b m n ha hrel
    have ha2 : a * a = 1 := by rw [← pow_two]; exact ha
    have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
    have conj : ∀ (x : G) (k : ℤ), a * x ^ k * a = (a * x * a) ^ k := by
      intro x k
      have := conj_zpow (i := k) (a := a) (b := x)
      rw [hinv] at this
      exact this.symm
    have hrel' : a * b ^ n * a = b ^ m := by
      rw [← hrel]
      simp only [← mul_assoc, ha2, one_mul]
      rw [mul_assoc, ha2, mul_one]
    have e1 : a * b ^ (m * n) * a = b ^ (n * n) := by
      rw [zpow_mul, conj, hrel, ← zpow_mul]
    have e2 : a * b ^ (m * n) * a = b ^ (m * m) := by
      rw [mul_comm m n, zpow_mul, conj, hrel', ← zpow_mul]
    refine ⟨?_, fun h => sub_ne_zero.mpr h, ?_⟩
    · rw [zpow_sub, pow_two, pow_two, ← e1, e2, mul_inv_cancel]
    · rintro rfl
      rw [← hrel, zpow_zero, mul_one, ha2]
  · refine ⟨by norm_num, Equiv.swap 0 1, finRotate 3, ?_⟩
    decide
  · refine ⟨by norm_num, DihedralGroup.sr 0, DihedralGroup.r 1, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · exact DihedralGroup.orderOf_r_one
  · intro m; ring
  · intro k
    refine ⟨DihedralGroup.sr 0, DihedralGroup.r 1, ?_, ?_, DihedralGroup.orderOf_r_one⟩
    · rw [pow_two, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
    · intro m
      rw [DihedralGroup.r_one_zpow, DihedralGroup.r_one_zpow, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr]
      congr 1
      push_cast
      ring

/-- x.grp.foundations.first-consequences.15.solution -/
theorem first15 :
    (∀ (G : Type*) [Group G] [Finite G] (A : Set G), Nat.card G < 2 * A.ncard →
      ∀ g : G, ∃ a ∈ A, ∃ b ∈ A, a * b = g) ∧
    (∃ A : Set (Multiplicative (ZMod 2)), 2 * A.ncard = Nat.card (Multiplicative (ZMod 2)) ∧
      ∃ g, ¬ ∃ a ∈ A, ∃ b ∈ A, a * b = g) := by
  constructor
  · intro G _ _ A hA g
    by_contra hc
    have hinj : Function.Injective (fun b : G => g * b⁻¹) := fun x y h =>
      inv_injective (mul_left_cancel h)
    have hdisj : Disjoint A ((fun b : G => g * b⁻¹) '' A) := by
      rw [Set.disjoint_left]
      rintro a ha ⟨b, hb, h⟩
      apply hc
      refine ⟨a, ha, b, hb, ?_⟩
      have h' : g * b⁻¹ = a := h
      rw [← h', inv_mul_cancel_right]
    have h1 := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ hinj] at h1
    have h2 := Set.ncard_le_card (A ∪ (fun b : G => g * b⁻¹) '' A)
    omega
  · refine ⟨{1}, ?_, Multiplicative.ofAdd 1, ?_⟩
    · rw [Set.ncard_singleton, Nat.card_eq_fintype_card]; rfl
    · rintro ⟨a, ha, b, hb, h⟩
      rw [Set.mem_singleton_iff] at ha hb
      subst ha hb
      revert h
      decide

lemma closure_eq_set {G : Type*} [Group G] (g S : Set G) (hg : g ⊆ S) (h1 : (1 : G) ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (hS : S ⊆ Subgroup.closure g) : (Subgroup.closure g : Set G) = S := by
  apply Set.Subset.antisymm _ hS
  let H : Subgroup G :=
    { carrier := S
      one_mem' := h1
      mul_mem' := fun ha hb => hm _ ha _ hb
      inv_mem' := fun ha => hi _ ha }
  have : Subgroup.closure g ≤ H := (Subgroup.closure_le H).2 hg
  exact this

lemma closure_pair {G : Type*} [Group G] [DecidableEq G] (x y : G) (hx : x * x = 1) (hy : y * y = 1)
    (hc : x * y = y * x) :
    (Subgroup.closure ({x, y} : Set G) : Set G) = {1, x, y, x * y} := by
  have hix : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hiy : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have mx : x ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
  have my : y ∈ Subgroup.closure ({x, y} : Set G) := Subgroup.subset_closure (by simp)
  have c1 : ∀ z, x * (x * z) = z := fun z => by rw [← mul_assoc, hx, one_mul]
  have c2 : ∀ z, y * (y * z) = z := fun z => by rw [← mul_assoc, hy, one_mul]
  have c3 : y * x = x * y := hc.symm
  have c4 : ∀ z, y * (x * z) = x * (y * z) := fun z => by rw [← mul_assoc, c3, mul_assoc]
  apply closure_eq_set
  · rintro z (rfl | rfl) <;> simp
  · simp
  · intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [mul_assoc, one_mul, mul_one, hx, hy, c1, c2, c3, c4, true_or, or_true]
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp only [mul_inv_rev, inv_one, hix, hiy, c3, true_or, or_true]
  · rintro a (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact mx
    · exact my
    · exact mul_mem mx my

/-- x.grp.foundations.generated-subgroup.01.solution -/
theorem gen01 :
    AddSubgroup.closure ({6, 10, 15} : Set ℤ) = ⊤ ∧
    (AddSubgroup.closure ({8, 12} : Set (ZMod 18)) : Set (ZMod 18))
      = {0, 2, 4, 6, 8, 10, 12, 14, 16} ∧
    (let r : Equiv.Perm (Fin 4) := finRotate 4;
     let s : Equiv.Perm (Fin 4) := Equiv.swap 1 3;
     r ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧ r ^ 2 * s = Equiv.swap 0 2 ∧
     r ^ 4 = 1 ∧ s ^ 2 = 1 ∧ s * r * s = r⁻¹ ∧
     (Subgroup.closure ({r ^ 2, s} : Set (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4)))
       = {1, r ^ 2, s, r ^ 2 * s}) ∧
    (let n : QuaternionGroup 2 := QuaternionGroup.a 2;
     let i : QuaternionGroup 2 := QuaternionGroup.a 1;
     let mi : QuaternionGroup 2 := QuaternionGroup.a 3;
     (Subgroup.closure ({n} : Set (QuaternionGroup 2)) : Set (QuaternionGroup 2)) = {1, n} ∧
     (Subgroup.closure ({i} : Set (QuaternionGroup 2)) : Set (QuaternionGroup 2)) = {1, i, n, mi} ∧
     (Subgroup.closure ({i, n} : Set (QuaternionGroup 2)) : Set (QuaternionGroup 2))
       = {1, i, n, mi}) ∧
    (let x : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3;
     let y : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3;
     (Subgroup.closure ({x, y} : Set (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4)))
       = {1, x, y, Equiv.swap 0 3 * Equiv.swap 1 2}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    have h1 : (1 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) := by
      have a : (6 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      have b : (10 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      have c : (15 : ℤ) ∈ AddSubgroup.closure ({6, 10, 15} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      simpa using sub_mem (add_mem a b) c
    simpa using zsmul_mem h1 z
  · apply Set.Subset.antisymm
    · let H : AddSubgroup (ZMod 18) :=
        { carrier := {0, 2, 4, 6, 8, 10, 12, 14, 16}
          zero_mem' := by simp
          add_mem' := by
            intro a b ha hb
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
            revert ha hb
            revert a b
            decide
          neg_mem' := by
            intro a ha
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
            revert ha
            revert a
            decide }
      have : AddSubgroup.closure ({8, 12} : Set (ZMod 18)) ≤ H := by
        rw [AddSubgroup.closure_le]
        rintro z (rfl | rfl)
        · change (8 : ZMod 18) ∈ ({0, 2, 4, 6, 8, 10, 12, 14, 16} : Set (ZMod 18))
          simp
        · change (12 : ZMod 18) ∈ ({0, 2, 4, 6, 8, 10, 12, 14, 16} : Set (ZMod 18))
          simp
      exact this
    · intro z hz
      have a : (8 : ZMod 18) ∈ AddSubgroup.closure ({8, 12} : Set (ZMod 18)) :=
        AddSubgroup.subset_closure (by simp)
      have b : (12 : ZMod 18) ∈ AddSubgroup.closure ({8, 12} : Set (ZMod 18)) :=
        AddSubgroup.subset_closure (by simp)
      have two : (2 : ZMod 18) ∈ AddSubgroup.closure ({8, 12} : Set (ZMod 18)) := by
        have h' : (2 : ZMod 18) = 8 + 12 := by decide
        rw [h']; exact add_mem a b
      have all : ∀ k : ℕ, (k : ZMod 18) * 2 ∈ AddSubgroup.closure ({8, 12} : Set (ZMod 18)) := by
        intro k
        rw [← nsmul_eq_mul]
        exact nsmul_mem two k
      have : ∃ k : Fin 9, z = ((k : ℕ) : ZMod 18) * 2 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        revert hz
        revert z
        decide
      obtain ⟨k, rfl⟩ := this
      exact all k
  · refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    have h := closure_pair (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) (Equiv.swap 1 3)
      (by decide) (by decide) (by decide)
    exact h
  · have key : ∀ (g : Set (QuaternionGroup 2)),
        g ⊆ {1, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3} →
        QuaternionGroup.a 1 ∈ Subgroup.closure g →
        (Subgroup.closure g : Set (QuaternionGroup 2))
          = {1, QuaternionGroup.a 1, QuaternionGroup.a 2, QuaternionGroup.a 3} := by
      intro g hg hi
      apply closure_eq_set _ _ hg
      · simp
      · intro x hx y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> decide
      · rintro x (rfl | rfl | rfl | rfl)
        · exact one_mem _
        · exact hi
        · have : (QuaternionGroup.a 2 : QuaternionGroup 2)
              = QuaternionGroup.a 1 * QuaternionGroup.a 1 := by decide
          rw [this]; exact mul_mem hi hi
        · have : (QuaternionGroup.a 3 : QuaternionGroup 2)
              = QuaternionGroup.a 1 * QuaternionGroup.a 1 * QuaternionGroup.a 1 := by decide
          rw [this]; exact mul_mem (mul_mem hi hi) hi
    refine ⟨?_, ?_, ?_⟩
    · have mn : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈
          Subgroup.closure ({QuaternionGroup.a 2} : Set (QuaternionGroup 2)) :=
        Subgroup.subset_closure rfl
      apply closure_eq_set
      · simp
      · simp
      · intro x hx y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> decide
      · rintro x (rfl | rfl)
        · exact one_mem _
        · exact mn
    · exact key _ (by simp) (Subgroup.subset_closure rfl)
    · refine key _ ?_ (Subgroup.subset_closure (by simp))
      rintro x (rfl | rfl) <;> simp
  · have h := closure_pair (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))
      (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide) (by decide)
    have e : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))
        * (Equiv.swap 0 2 * Equiv.swap 1 3) = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
    rw [e] at h
    exact h

/-- x.grp.foundations.generated-subgroup.08.solution -/
theorem gen08 (G : Type*) [Group G] (T : Set G) :
    (∀ g t : G, g * t = t * g →
      g⁻¹ * (g * t) * g⁻¹ = g⁻¹ * (t * g) * g⁻¹ ∧
      g⁻¹ * (g * t) * g⁻¹ = t * g⁻¹ ∧ g⁻¹ * (t * g) * g⁻¹ = g⁻¹ * t) ∧
    (∀ g ∈ {g : G | ∀ t ∈ T, g * t = t * g},
      g⁻¹ ∈ {g : G | ∀ t ∈ T, g * t = t * g}) := by
  have key : ∀ g t : G, g * t = t * g →
      g⁻¹ * (g * t) * g⁻¹ = g⁻¹ * (t * g) * g⁻¹ ∧
      g⁻¹ * (g * t) * g⁻¹ = t * g⁻¹ ∧ g⁻¹ * (t * g) * g⁻¹ = g⁻¹ * t := by
    intro g t h
    refine ⟨by rw [h], by rw [inv_mul_cancel_left], ?_⟩
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨key, fun g hg t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := key g t (hg t ht)
  rw [← h3, ← h1, h2]

/-- x.grp.foundations.generated-subgroup.06.solution -/
theorem gen06 :
    (∀ (G : Type*) [Group G] (S : Set G),
      let P : Set G := {x | ∃ l : List G, (∀ y ∈ l, y ∈ S) ∧ l.prod = x};
      ((1 : G) ∈ P ∧ S ⊆ P) ∧ (∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) ∧
      (∀ l : List G, (l.prod)⁻¹ = (l.map (·⁻¹)).reverse.prod) ∧
      (∀ H : Subgroup G, S ⊆ H → P ⊆ H) ∧
      ((∀ x ∈ P, x⁻¹ ∈ P) → P = Subgroup.closure S) ∧
      ((∀ x ∈ S, IsOfFinOrder x) → P = Subgroup.closure S) ∧
      (Finite G → P = Subgroup.closure S)) ∧
    (let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd 1};
     let P : Set (Multiplicative ℤ) := {x | ∃ l : List (Multiplicative ℤ), (∀ y ∈ l, y ∈ S) ∧ l.prod = x};
     P = {x | 0 ≤ Multiplicative.toAdd x} ∧ (∃ x ∈ P, x⁻¹ ∉ P) ∧ P ≠ Subgroup.closure S) := by
  constructor
  · intro G _ S P
    have h1 : (1 : G) ∈ P := ⟨[], by simp, by simp⟩
    have hS : S ⊆ P := fun x hx => ⟨[x], by simpa using hx, by simp⟩
    have hmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P := by
      rintro x ⟨l, hl, rfl⟩ y ⟨m, hm, rfl⟩
      refine ⟨l ++ m, fun z hz => ?_, by simp⟩
      rcases List.mem_append.1 hz with h | h
      exacts [hl z h, hm z h]
    have hsub : ∀ H : Subgroup G, S ⊆ H → P ⊆ H := by
      rintro H hH x ⟨l, hl, rfl⟩
      exact list_prod_mem (fun y hy => hH (hl y hy))
    have hcl : (∀ x ∈ P, x⁻¹ ∈ P) → P = Subgroup.closure S := by
      intro hinv
      apply Set.Subset.antisymm (hsub _ Subgroup.subset_closure)
      let H : Subgroup G :=
        { carrier := P
          one_mem' := h1
          mul_mem' := fun ha hb => hmul _ ha _ hb
          inv_mem' := fun ha => hinv _ ha }
      have : Subgroup.closure S ≤ H := (Subgroup.closure_le H).2 hS
      exact this
    have hfin : (∀ x ∈ S, IsOfFinOrder x) → P = Subgroup.closure S := by
      intro hf
      apply hcl
      have hpow : ∀ x ∈ S, ∀ n : ℕ, x ^ n ∈ P := by
        intro x hx n
        induction n with
        | zero => simpa using h1
        | succ n ih => rw [pow_succ]; exact hmul _ ih _ (hS hx)
      have hinvS : ∀ x ∈ S, x⁻¹ ∈ P := by
        intro x hx
        have hp : 0 < orderOf x := (hf x hx).orderOf_pos
        have : x⁻¹ = x ^ (orderOf x - 1) := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← pow_succ', Nat.sub_add_cancel hp, pow_orderOf_eq_one]
        rw [this]; exact hpow x hx _
      rintro _ ⟨l, hl, rfl⟩
      induction l with
      | nil => simpa using h1
      | cons a l ih =>
        rw [List.prod_cons, mul_inv_rev]
        exact hmul _ (ih (fun y hy => hl y (by simp [hy]))) _ (hinvS a (hl a (by simp)))
    refine ⟨⟨h1, hS⟩, hmul, fun l => ?_, hsub, hcl, hfin, fun _ => hfin (fun x _ => isOfFinOrder_of_finite x)⟩
    exact List.prod_inv_reverse l
  · intro S P
    have hP : P = {x | 0 ≤ Multiplicative.toAdd x} := by
      ext x
      constructor
      · rintro ⟨l, hl, rfl⟩
        have : l = List.replicate l.length (Multiplicative.ofAdd 1) :=
          List.eq_replicate_iff.2 ⟨rfl, fun y hy => hl y hy⟩
        rw [this, List.prod_replicate]
        simp
      · intro hx
        refine ⟨List.replicate (Multiplicative.toAdd x).toNat (Multiplicative.ofAdd 1),
          fun y hy => (List.mem_replicate.1 hy).2, ?_⟩
        rw [List.prod_replicate, ← ofAdd_nsmul]
        apply Multiplicative.toAdd.injective
        simpa using hx
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ P := by
      rw [hP]; simp
    have h2 : (Multiplicative.ofAdd (1 : ℤ))⁻¹ ∉ P := by
      rw [hP]; simp
    refine ⟨hP, ⟨_, h1, h2⟩, fun h => h2 ?_⟩
    rw [h]
    exact inv_mem (Subgroup.subset_closure rfl)

/-- The orders of the five middle lines G, C, E, H, A (B is first and F last) that keep G and C
before E and H before A. -/
lemma orders_count :
    let good : List (List Char) := "GCEHA".toList.permutations'.filter (fun l =>
      l.idxOf 'G' < l.idxOf 'E' ∧ l.idxOf 'C' < l.idxOf 'E' ∧ l.idxOf 'H' < l.idxOf 'A');
    good.length = 20 ∧ good.Nodup ∧
    "GCEHA".toList ∈ good ∧ "CGEHA".toList ∈ good ∧ "HAGCE".toList ∈ good ∧ "GHACE".toList ∈ good ∧
    (good.filter (fun l => l.idxOf 'A' = l.idxOf 'H' + 1)).length = 8 ∧
    (good.filter (fun l => l.idxOf 'A' = l.idxOf 'H' + 1 ∧
      ((l.idxOf 'E' = l.idxOf 'G' + 1 ∧ l.idxOf 'G' = l.idxOf 'C' + 1) ∨
       (l.idxOf 'E' = l.idxOf 'C' + 1 ∧ l.idxOf 'C' = l.idxOf 'G' + 1)))).toFinset =
      {"GCEHA".toList, "CGEHA".toList, "HAGCE".toList, "HACGE".toList} := by
  decide +kernel

/-- x.grp.foundations.generated-subgroup.07.solution. Besides the result, each line is stated as an
implication from the lines it uses; the last part counts the admissible orders. -/
theorem gen07 :
    (∀ (G : Type*) [Group G] (S : Set G),
      -- B
      let val : List (G × Bool) → G := fun l => (l.map (fun p => if p.2 then p.1 else p.1⁻¹)).prod;
      let W : Set G := {v | ∃ l : List (G × Bool), (∀ p ∈ l, p.1 ∈ S) ∧ val l = v};
      let I : Subgroup G := sInf {H : Subgroup G | S ⊆ H};
      let lineG : Prop := (1 : G) ∈ W ∧ S ⊆ W;
      let lineC : Prop := (∀ l m, val (l ++ m) = val l * val m) ∧
        (∀ l, val (l.reverse.map (fun p => (p.1, !p.2))) = (val l)⁻¹) ∧
        (∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) ∧ (∀ x ∈ W, x⁻¹ ∈ W);
      let lineE : Prop := (∃ K : Subgroup G, (K : Set G) = W ∧ S ⊆ K) ∧ (I : Set G) ⊆ W;
      let lineH : Prop := ∀ H : Subgroup G, S ⊆ H →
        ∀ l : List (G × Bool), (∀ p ∈ l, p.1 ∈ S) → val l ∈ H;
      let lineA : Prop := (∀ H : Subgroup G, S ⊆ H → W ⊆ H) ∧ W ⊆ I;
      let lineF : Prop := (I : Set G) = W;
      lineG ∧ lineC ∧ (lineG → lineC → lineE) ∧ lineH ∧ (lineH → lineA) ∧
        (lineA → lineE → lineF) ∧ lineF) ∧
    -- line D fails
    (let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd 1};
     S.Finite ∧ Set.Infinite {v : Multiplicative ℤ | ∃ l : List (Multiplicative ℤ × Bool),
       (∀ p ∈ l, p.1 ∈ S) ∧ (l.map (fun p => if p.2 then p.1 else p.1⁻¹)).prod = v}) ∧
    -- the admissible orders
    (let good : List (List Char) := "GCEHA".toList.permutations'.filter (fun l =>
       l.idxOf 'G' < l.idxOf 'E' ∧ l.idxOf 'C' < l.idxOf 'E' ∧ l.idxOf 'H' < l.idxOf 'A');
     good.length = 20 ∧ good.Nodup ∧
     "GCEHA".toList ∈ good ∧ "CGEHA".toList ∈ good ∧ "HAGCE".toList ∈ good ∧
     "GHACE".toList ∈ good ∧
     (good.filter (fun l => l.idxOf 'A' = l.idxOf 'H' + 1)).length = 8 ∧
     (good.filter (fun l => l.idxOf 'A' = l.idxOf 'H' + 1 ∧
       ((l.idxOf 'E' = l.idxOf 'G' + 1 ∧ l.idxOf 'G' = l.idxOf 'C' + 1) ∨
        (l.idxOf 'E' = l.idxOf 'C' + 1 ∧ l.idxOf 'C' = l.idxOf 'G' + 1)))).toFinset =
       {"GCEHA".toList, "CGEHA".toList, "HAGCE".toList, "HACGE".toList}) := by
  refine ⟨?_, ?_, orders_count⟩
  · intro G _ S val W I lineG lineC lineE lineH lineA lineF
    have happ : ∀ l m, val (l ++ m) = val l * val m := by
      intro l m; simp [val]
    have hinv : ∀ l, val (l.reverse.map (fun p => (p.1, !p.2))) = (val l)⁻¹ := by
      intro l
      induction l with
      | nil => simp [val]
      | cons a l ih =>
        rw [List.reverse_cons, List.map_append, happ, ih]
        have : val (a :: l) = (if a.2 then a.1 else a.1⁻¹) * val l := by simp [val]
        rw [this, mul_inv_rev]
        congr 1
        obtain ⟨x, b⟩ := a
        cases b <;> simp [val]
    have hG : lineG :=
      ⟨⟨[], by simp, by simp [val]⟩, fun x hx => ⟨[(x, true)], by simpa using hx, by simp [val]⟩⟩
    have hC : lineC := by
      refine ⟨happ, hinv, ?_, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
        refine ⟨l ++ m, fun p hp => ?_, happ l m⟩
        rcases List.mem_append.1 hp with h | h
        exacts [hl p h, hm p h]
      · rintro _ ⟨l, hl, rfl⟩
        refine ⟨_, fun p hp => ?_, hinv l⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        exact hl q (List.mem_reverse.1 hq)
    have hE : lineG → lineC → lineE := by
      intro g c
      let WG : Subgroup G :=
        { carrier := W
          one_mem' := g.1
          mul_mem' := fun ha hb => c.2.2.1 _ ha _ hb
          inv_mem' := fun ha => c.2.2.2 _ ha }
      have hSW : S ⊆ WG := g.2
      have h1 : I ≤ WG := sInf_le hSW
      exact ⟨⟨WG, rfl, hSW⟩, h1⟩
    have hH : lineH := by
      intro H hH l hl
      apply list_prod_mem
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      split
      · exact hH (hl p hp)
      · exact inv_mem (hH (hl p hp))
    have hA : lineH → lineA := by
      intro h
      have hW : ∀ H : Subgroup G, S ⊆ H → W ⊆ H := by
        rintro H hS v ⟨l, hl, rfl⟩
        exact h H hS l hl
      refine ⟨hW, fun v hv => ?_⟩
      change v ∈ I
      rw [Subgroup.mem_sInf]
      intro H hH
      exact hW H hH hv
    have hF : lineA → lineE → lineF := fun a e => Set.Subset.antisymm e.2 a.2
    exact ⟨hG, hC, hE, hH, hA, hF, hF (hA hH) (hE hG hC)⟩
  · intro S
    refine ⟨Set.finite_singleton _, ?_⟩
    have : Function.Injective (fun n : ℕ => (Multiplicative.ofAdd (1:ℤ)) ^ n) := by
      intro a b h
      have := congrArg Multiplicative.toAdd h
      simpa using this
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective this)
    rintro _ ⟨n, rfl⟩
    refine ⟨List.replicate n (Multiplicative.ofAdd 1, true), fun p hp => ?_, by simp⟩
    rw [(List.mem_replicate.1 hp).2]
    rfl

/-- x.grp.foundations.generated-subgroup.02.solution -/
theorem gen02 :
    (Finset.univ.image (fun u : (ZMod 15)ˣ => (u : ZMod 15)) = {1, 2, 4, 7, 8, 11, 13, 14}) ∧
    (∀ u : (ZMod 15)ˣ, ((u : ZMod 15) = 1 → orderOf u = 1) ∧
      ((u : ZMod 15) ∈ ({4, 11, 14} : Finset (ZMod 15)) → orderOf u = 2) ∧
      ((u : ZMod 15) ∈ ({2, 7, 8, 13} : Finset (ZMod 15)) → orderOf u = 4)) ∧
    (∀ a b c d : (ZMod 15)ˣ, (a : ZMod 15) = 2 → (b : ZMod 15) = 4 → (c : ZMod 15) = 11 →
      (d : ZMod 15) = 14 →
      (∀ u : (ZMod 15)ˣ, u ∈ Subgroup.closure ({a} : Set (ZMod 15)ˣ) ↔
        (u : ZMod 15) ∈ ({1, 2, 4, 8} : Finset (ZMod 15))) ∧
      (∀ u : (ZMod 15)ˣ, u ∈ Subgroup.closure ({b, c} : Set (ZMod 15)ˣ) ↔
        (u : ZMod 15) ∈ ({1, 4, 11, 14} : Finset (ZMod 15))) ∧
      Subgroup.closure ({a, d} : Set (ZMod 15)ˣ) = ⊤) ∧
    ¬ IsCyclic (ZMod 15)ˣ ∧ Group.rank (ZMod 15)ˣ = 2 := by
  have ord : ∀ u : (ZMod 15)ˣ, ((u : ZMod 15) = 1 → orderOf u = 1) ∧
      ((u : ZMod 15) ∈ ({4, 11, 14} : Finset (ZMod 15)) → orderOf u = 2) ∧
      ((u : ZMod 15) ∈ ({2, 7, 8, 13} : Finset (ZMod 15)) → orderOf u = 4) := by
    intro u
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have : u = 1 := Units.ext h
      rw [this, orderOf_one]
    · refine orderOf_eq_prime (p := 2) ?_ ?_
      · revert h; revert u; decide
      · revert h; revert u; decide
    · refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
      · revert h; revert u; decide
      · revert h; revert u; decide
  have nc : ¬ IsCyclic (ZMod 15)ˣ := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    have all4 : ∀ x : (ZMod 15)ˣ, x ^ 4 = 1 := by decide
    have h4 : g ^ 4 = 1 := all4 g
    have hd := orderOf_dvd_of_pow_eq_one h4
    rw [hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hd
    have : Nat.totient 15 = 8 := by decide
    rw [this] at hd
    omega
  have gens : ∀ a b c d : (ZMod 15)ˣ, (a : ZMod 15) = 2 → (b : ZMod 15) = 4 → (c : ZMod 15) = 11 →
      (d : ZMod 15) = 14 →
      (∀ u : (ZMod 15)ˣ, u ∈ Subgroup.closure ({a} : Set (ZMod 15)ˣ) ↔
        (u : ZMod 15) ∈ ({1, 2, 4, 8} : Finset (ZMod 15))) ∧
      (∀ u : (ZMod 15)ˣ, u ∈ Subgroup.closure ({b, c} : Set (ZMod 15)ˣ) ↔
        (u : ZMod 15) ∈ ({1, 4, 11, 14} : Finset (ZMod 15))) ∧
      Subgroup.closure ({a, d} : Set (ZMod 15)ˣ) = ⊤ := by
    intro a b c d ha hb hc hd
    have ma : a ∈ Subgroup.closure ({a} : Set (ZMod 15)ˣ) := Subgroup.subset_closure rfl
    refine ⟨?_, ?_, ?_⟩
    · have : (Subgroup.closure ({a} : Set (ZMod 15)ˣ) : Set (ZMod 15)ˣ) = {1, a, a * a, a * a * a} := by
        have ea : a = ⟨2, 8, by decide, by decide⟩ := Units.ext ha
        apply closure_eq_set
        · simp
        · simp
        · subst ea
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> decide
        · subst ea
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro x (rfl | rfl | rfl | rfl) <;> decide
        · rintro x (rfl | rfl | rfl | rfl)
          exacts [one_mem _, ma, mul_mem ma ma, mul_mem (mul_mem ma ma) ma]
      intro u
      rw [← SetLike.mem_coe, this]
      have ea : a = ⟨2, 8, by decide, by decide⟩ := Units.ext ha
      subst ea
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert u; decide
    · have eb : b = ⟨4, 4, by decide, by decide⟩ := Units.ext hb
      have ec : c = ⟨11, 11, by decide, by decide⟩ := Units.ext hc
      intro u
      rw [← SetLike.mem_coe, closure_pair b c (by subst eb; decide) (by subst ec; decide)
        (mul_comm _ _)]
      subst eb ec
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      revert u; decide
    · have ea : a = ⟨2, 8, by decide, by decide⟩ := Units.ext ha
      have ed : d = ⟨14, 14, by decide, by decide⟩ := Units.ext hd
      have ma' : a ∈ Subgroup.closure ({a, d} : Set (ZMod 15)ˣ) := Subgroup.subset_closure (by simp)
      have md : d ∈ Subgroup.closure ({a, d} : Set (ZMod 15)ˣ) := Subgroup.subset_closure (by simp)
      rw [eq_top_iff]
      intro u hu
      clear hu
      have : u ∈ [1, a, a * a, a * a * a, d, a * d, a * a * d, a * a * a * d] := by
        subst ea ed
        revert u; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [one_mem _, ma', mul_mem ma' ma', mul_mem (mul_mem ma' ma') ma', md, mul_mem ma' md,
        mul_mem (mul_mem ma' ma') md, mul_mem (mul_mem (mul_mem ma' ma') ma') md]
  refine ⟨by decide, ord, gens, nc, ?_⟩
  have h2 : Group.rank (ZMod 15)ˣ ≤ 2 := by
    let a : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩
    let d : (ZMod 15)ˣ := ⟨14, 14, by decide, by decide⟩
    have h := (gens a ⟨4, 4, by decide, by decide⟩ ⟨11, 11, by decide, by decide⟩ d rfl rfl rfl rfl).2.2
    have := Group.rank_le (G := (ZMod 15)ˣ) (S := {a, d}) (by simpa using h)
    exact this.trans Finset.card_le_two
  have h1 : ¬ Group.rank (ZMod 15)ˣ ≤ 1 := by
    intro h
    obtain ⟨S, hS, hc⟩ := Group.rank_spec (ZMod 15)ˣ
    rw [← hS] at h
    obtain ⟨g, hg⟩ := Finset.card_le_one_iff_subset_singleton.1 h
    apply nc
    refine ⟨g, fun x => ?_⟩
    have : Subgroup.closure (S : Set (ZMod 15)ˣ) ≤ Subgroup.zpowers g := by
      rw [Subgroup.closure_le]
      intro y hy
      have := Finset.mem_singleton.1 (hg hy)
      rw [this]; exact Subgroup.mem_zpowers g
    exact this (hc ▸ Subgroup.mem_top x)
  omega

/-- x.grp.foundations.generated-subgroup.03.solution -/
theorem gen03 :
    ∀ U L P : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2),
      (U : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 1; 0, 1] →
      (L : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 0; 1, 1] →
      (P : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 0] →
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
      (((U * L : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) : Matrix (Fin 2) (Fin 2) (ZMod 2))
        = !![0, 1; 1, 1] ∧
      (((L * U : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) : Matrix (Fin 2) (Fin 2) (ZMod 2))
        = !![1, 1; 1, 0] ∧
      (((U * L * U : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) : Matrix (Fin 2) (Fin 2) (ZMod 2))
        = !![0, 1; 1, 0] ∧
      [1, U, L, U * L, L * U, U * L * U].Nodup ∧
      (∀ g, g ∈ [1, U, L, U * L, L * U, U * L * U]) ∧
      Subgroup.closure ({U, L} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) = ⊤ ∧
      (Subgroup.closure ({U} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) :
        Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) = {1, U} ∧
      L * U * L = U * L * U ∧ P * U * P = L ∧
      Subgroup.closure ({P, U} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) = ⊤ := by
  intro U L P hU hL hP
  have eU : U = Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by decide) := Units.ext hU
  have eL : L = Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by decide) := Units.ext hL
  have eP : P = Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by decide) := Units.ext hP
  have card : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have nodup : [1, U, L, U * L, L * U, U * L * U].Nodup := by
    subst eU eL; decide
  have all : ∀ g, g ∈ [1, U, L, U * L, L * U, U * L * U] := by
    subst eU eL; decide
  have gen : ∀ H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)),
      U ∈ H → L ∈ H → H = ⊤ := by
    intro H hu hl
    rw [eq_top_iff]
    intro g _
    have := all g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, hu, hl, mul_mem hu hl, mul_mem hl hu, mul_mem (mul_mem hu hl) hu]
  have U2 : U * U = 1 := by subst eU; decide
  have PUP : P * U * P = L := by subst eU eL eP; decide
  refine ⟨card, ?_, ?_, ?_, nodup, all, ?_, ?_, ?_, PUP, ?_⟩
  · rw [Units.val_mul, hU, hL]; decide
  · rw [Units.val_mul, hU, hL]; decide
  · rw [Units.val_mul, Units.val_mul, hU, hL]; decide
  · exact gen _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  · have mu : U ∈ Subgroup.closure ({U} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) :=
      Subgroup.subset_closure rfl
    apply closure_eq_set
    · simp
    · simp
    · rintro x (rfl | rfl) y (rfl | rfl) <;> simp [U2]
    · rintro x (rfl | rfl)
      · simp
      · rw [inv_eq_of_mul_eq_one_right U2]; simp
    · rintro x (rfl | rfl)
      exacts [one_mem _, mu]
  · subst eU eL; decide
  · have mp : P ∈ Subgroup.closure ({P, U} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) :=
      Subgroup.subset_closure (by simp)
    have mu : U ∈ Subgroup.closure ({P, U} : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) :=
      Subgroup.subset_closure (by simp)
    exact gen _ mu (PUP ▸ mul_mem (mul_mem mp mu) mp)

/-- A set is an irredundant generating set. -/
def Irred {G : Type*} [Group G] (X : Set G) : Prop :=
  Subgroup.closure X = ⊤ ∧ ∀ x ∈ X, Subgroup.closure (X \ {x}) ≠ ⊤

lemma irred_iff {G : Type*} [Group G] (R : G → G → Prop)
    (hgen : ∀ x y, R x y → Subgroup.closure ({x, y} : Set G) = ⊤)
    (hex : ∀ X : Set G, Subgroup.closure X = ⊤ → ∃ x ∈ X, ∃ y ∈ X, R x y)
    (hne : ∀ x y, R x y → x ≠ y)
    (hsing : ∀ x : G, Subgroup.closure ({x} : Set G) ≠ ⊤)
    (X : Set G) : Irred X ↔ ∃ x y, R x y ∧ X = {x, y} := by
  constructor
  · rintro ⟨h, hi⟩
    obtain ⟨x, hx, y, hy, hr⟩ := hex X h
    refine ⟨x, y, hr, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · by_contra hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      apply hi z hz
      rw [eq_top_iff, ← hgen x y hr]
      apply Subgroup.closure_mono
      rintro w (rfl | rfl)
      · exact ⟨hx, fun e => hc.1 (Set.mem_singleton_iff.1 e).symm⟩
      · exact ⟨hy, fun e => hc.2 (Set.mem_singleton_iff.1 e).symm⟩
    · rintro w (rfl | rfl)
      exacts [hx, hy]
  · rintro ⟨x, y, hr, rfl⟩
    refine ⟨hgen x y hr, fun z hz h => ?_⟩
    have key : ∀ w : G, ({x, y} : Set G) \ {z} ⊆ {w} → False := by
      intro w hw
      apply hsing w
      rw [eq_top_iff, ← h]
      exact Subgroup.closure_mono hw
    rcases hz with rfl | hz
    · refine key y (fun w hw => ?_)
      rcases hw with ⟨rfl | hw, hn⟩
      · exact absurd rfl hn
      · exact hw
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      refine key x (fun w hw => ?_)
      rcases hw with ⟨rfl | hw, hn⟩
      · rfl
      · exact absurd hw hn

lemma not_top_of_comm {G : Type*} [Group G] (hG : ∃ a b : G, a * b ≠ b * a) (X : Set G)
    (h : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) : Subgroup.closure X ≠ ⊤ := by
  intro htop
  obtain ⟨a, b, hab⟩ := hG
  have := Subgroup.isMulCommutative_closure (fun x hx y hy _ => h x hx y hy)
  have ha : a ∈ Subgroup.closure X := htop ▸ Subgroup.mem_top a
  have hb : b ∈ Subgroup.closure X := htop ▸ Subgroup.mem_top b
  have := mul_comm' (⟨a, ha⟩ : Subgroup.closure X) ⟨b, hb⟩
  exact hab (congrArg Subtype.val this)

lemma rank_eq_two {G : Type*} [Group G] [Group.FG G] (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hG : ∃ x y : G, x * y ≠ y * x) :
    Group.rank G = 2 := by
  classical
  have h2 : Group.rank G ≤ 2 := by
    have := Group.rank_le (G := G) (S := {a, b}) (by simpa using hgen)
    exact this.trans Finset.card_le_two
  have h1 : ¬ Group.rank G ≤ 1 := by
    intro h
    obtain ⟨S, hS, hc⟩ := Group.rank_spec G
    rw [← hS] at h
    obtain ⟨g, hg⟩ := Finset.card_le_one_iff_subset_singleton.1 h
    refine not_top_of_comm hG (S : Set G) (fun x hx y hy => ?_) hc
    rw [Finset.mem_singleton.1 (hg hx), Finset.mem_singleton.1 (hg hy)]
  omega

/-- x.grp.foundations.generated-subgroup.05.solution -/
theorem gen05 :
    (∀ (V : Type) [Group V] (a b : V), a ^ 2 = 1 → b ^ 2 = 1 → a * b = b * a →
      [1, a, b, a * b].Nodup → (∀ v : V, v ∈ [1, a, b, a * b]) →
      {X : Set V | Irred X} = {{a, b}, {a, a * b}, {b, a * b}} ∧
      ({a, b} : Set V) ≠ {a, a * b} ∧ ({a, b} : Set V) ≠ {b, a * b} ∧
      ({a, a * b} : Set V) ≠ {b, a * b}) ∧
    ((∀ X : Set (Equiv.Perm (Fin 3)), Irred X ↔
        ∃ x y, X = {x, y} ∧ ((x ^ 2 = 1 ∧ x ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ 1 ∧ x ≠ y) ∨
          (x ^ 3 = 1 ∧ x ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ 1))) ∧
      {X : Set (Equiv.Perm (Fin 3)) | Irred X}.ncard = 9) ∧
    Group.rank (DihedralGroup 4) = 2 ∧ Group.rank (QuaternionGroup 2) = 2 ∧
    Group.rank (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ a b ha hb hab hn hall
    classical
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hn
    obtain ⟨⟨h1a, h1b, h1c⟩, ⟨hab', hac⟩, hbc⟩ := hn
    have haa : a * a = 1 := by rw [← pow_two]; exact ha
    have hbb : b * b = 1 := by rw [← pow_two]; exact hb
    have hall' : ∀ v : V, v = 1 ∨ v = a ∨ v = b ∨ v = a * b := by
      intro v; simpa using hall v
    have c1 : ∀ z, a * (a * z) = z := fun z => by rw [← mul_assoc, haa, one_mul]
    have c3 : b * a = a * b := hab.symm
    have aab : a * (a * b) = b := c1 b
    have bab : b * (a * b) = a := by rw [← mul_assoc, c3, mul_assoc, hbb, mul_one]
    have aba : (a * b) * a = b := by rw [hab, mul_assoc, haa, mul_one]
    have abb : (a * b) * b = a := by rw [mul_assoc, hbb, mul_one]
    let R : V → V → Prop := fun x y => x ≠ 1 ∧ y ≠ 1 ∧ x ≠ y
    have hgen : ∀ x y, R x y → Subgroup.closure ({x, y} : Set V) = ⊤ := by
      rintro x y ⟨hx, hy, hxy⟩
      have mx : x ∈ Subgroup.closure ({x, y} : Set V) := Subgroup.subset_closure (by simp)
      have my : y ∈ Subgroup.closure ({x, y} : Set V) := Subgroup.subset_closure (by simp)
      have H : ∀ H : Subgroup V, a ∈ H → b ∈ H → H = ⊤ := by
        intro H h1 h2
        rw [eq_top_iff]
        intro v _
        rcases hall' v with rfl | rfl | rfl | rfl
        exacts [one_mem _, h1, h2, mul_mem h1 h2]
      have P2 : ∀ K : Subgroup V, a ∈ K → a * b ∈ K → a ∈ K ∧ b ∈ K := fun K h1 h2 =>
        ⟨h1, by have := mul_mem h1 h2; rwa [aab] at this⟩
      have P3 : ∀ K : Subgroup V, b ∈ K → a * b ∈ K → a ∈ K ∧ b ∈ K := fun K h1 h2 =>
        ⟨by have := mul_mem h2 h1; rwa [abb] at this, h1⟩
      have key : a ∈ Subgroup.closure ({x, y} : Set V) ∧ b ∈ Subgroup.closure ({x, y} : Set V) := by
        generalize Subgroup.closure ({x, y} : Set V) = K at mx my ⊢
        rcases hall' x with h | h | h | h
        · exact absurd h hx
        all_goals
          rcases hall' y with k | k | k | k
          · exact absurd k hy
          all_goals rw [h] at mx; rw [k] at my
        · exact absurd (h.trans k.symm) hxy
        · exact ⟨mx, my⟩
        · exact P2 _ mx my
        · exact ⟨my, mx⟩
        · exact absurd (h.trans k.symm) hxy
        · exact P3 _ mx my
        · exact P2 _ my mx
        · exact P3 _ my mx
        · exact absurd (h.trans k.symm) hxy
      exact H _ key.1 key.2
    have hsing : ∀ x : V, Subgroup.closure ({x} : Set V) ≠ ⊤ := by
      intro x h
      have hx2 : x * x = 1 := by
        rcases hall' x with h | h | h | h <;> rw [h]
        · exact one_mul 1
        · exact haa
        · exact hbb
        · rw [← mul_assoc, aba, hbb]
      have := closure_pair x 1 hx2 (one_mul 1) (by rw [mul_one, one_mul])
      have sub : Subgroup.closure ({x} : Set V) ≤ Subgroup.closure ({x, 1} : Set V) :=
        Subgroup.closure_mono (by simp)
      have mem : ∀ v : V, v = 1 ∨ v = x := by
        intro v
        have hv : v ∈ Subgroup.closure ({x, 1} : Set V) := sub (h ▸ Subgroup.mem_top v)
        rw [← SetLike.mem_coe, this] at hv
        simp only [mul_one, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        tauto
      rcases mem a with h1 | h1
      · exact h1a h1.symm
      rcases mem b with h2 | h2
      · exact h1b h2.symm
      exact hab' (h1.trans h2.symm)
    have hex : ∀ X : Set V, Subgroup.closure X = ⊤ → ∃ x ∈ X, ∃ y ∈ X, R x y := by
      intro X hX
      by_contra hc
      have : ∃ w : V, X ⊆ {1, w} := by
        by_cases h : ∃ x ∈ X, x ≠ 1
        · obtain ⟨x, hx, hx1⟩ := h
          refine ⟨x, fun z hz => ?_⟩
          by_contra hz'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz'
          exact hc ⟨z, hz, x, hx, hz'.1, hx1, hz'.2⟩
        · push Not at h
          exact ⟨1, fun z hz => Or.inl (h z hz)⟩
      obtain ⟨w, hw⟩ := this
      apply hsing w
      rw [eq_top_iff, ← hX, Subgroup.closure_le]
      intro z hz
      rcases hw hz with h | h
      · rw [h]; exact one_mem _
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact Subgroup.subset_closure rfl
    have iff := irred_iff R hgen hex (fun x y h => h.2.2) hsing
    have r1 : R a b := ⟨Ne.symm h1a, Ne.symm h1b, hab'⟩
    have r2 : R a (a * b) := ⟨Ne.symm h1a, Ne.symm h1c, hac⟩
    have r3 : R b (a * b) := ⟨Ne.symm h1b, Ne.symm h1c, hbc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext X
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, iff]
      constructor
      · rintro ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
        rcases hall' x with h | h | h | h
        · exact absurd h hx
        all_goals
          rcases hall' y with k | k | k | k
          · exact absurd k hy
          all_goals
            first
              | exact absurd (h.trans k.symm) hxy
              | (rw [h, k]; simp [Set.pair_comm])
      · rintro (rfl | rfl | rfl)
        exacts [⟨_, _, r1, rfl⟩, ⟨_, _, r2, rfl⟩, ⟨_, _, r3, rfl⟩]
    · intro h
      have : b ∈ ({a, a * b} : Set V) := h ▸ (by simp)
      rcases this with h' | h'
      · exact hab' h'.symm
      · exact hbc h'
    · intro h
      have : a ∈ ({b, a * b} : Set V) := h ▸ (by simp)
      rcases this with h' | h'
      · exact hab' h'
      · exact hac h'
    · intro h
      have : a ∈ ({b, a * b} : Set V) := h ▸ (by simp)
      rcases this with h' | h'
      · exact hab' h'
      · exact hac h'
  · have nab : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a :=
      ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
    let R : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop := fun x y => x * y ≠ y * x
    have words : ∀ x y : Equiv.Perm (Fin 3), x * y ≠ y * x → ∀ g : Equiv.Perm (Fin 3),
        g ∈ [1, x, y, x * y, y * x, x * x, y * y, x * y * x, y * x * y, x * x * y, y * y * x] := by
      decide
    have hgen : ∀ x y, R x y → Subgroup.closure ({x, y} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      intro x y h
      have mx : x ∈ Subgroup.closure ({x, y} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.subset_closure (by simp)
      have my : y ∈ Subgroup.closure ({x, y} : Set (Equiv.Perm (Fin 3))) :=
        Subgroup.subset_closure (by simp)
      rw [eq_top_iff]
      intro g _
      have := words x y h g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with k | k | k | k | k | k | k | k | k | k | k <;> rw [k]
      exacts [one_mem _, mx, my, mul_mem mx my, mul_mem my mx, mul_mem mx mx, mul_mem my my,
        mul_mem (mul_mem mx my) mx, mul_mem (mul_mem my mx) my, mul_mem (mul_mem mx mx) my,
        mul_mem (mul_mem my my) mx]
    have hex : ∀ X : Set (Equiv.Perm (Fin 3)), Subgroup.closure X = ⊤ →
        ∃ x ∈ X, ∃ y ∈ X, R x y := by
      intro X hX
      by_contra hc
      refine not_top_of_comm nab X (fun x hx y hy => ?_) hX
      by_contra h
      exact hc ⟨x, hx, y, hy, h⟩
    have hsing : ∀ x : Equiv.Perm (Fin 3), Subgroup.closure ({x} : Set (Equiv.Perm (Fin 3))) ≠ ⊤ := by
      intro x
      refine not_top_of_comm nab _ (fun a ha b hb => ?_)
      rw [Set.mem_singleton_iff] at ha hb
      rw [ha, hb]
    have iff := irred_iff R hgen hex (fun x y h e => h (by rw [e])) hsing
    have class1 : ∀ x y : Equiv.Perm (Fin 3), x * y ≠ y * x →
        ((x ^ 2 = 1 ∧ x ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ 1 ∧ x ≠ y) ∨
          (x ^ 3 = 1 ∧ x ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ 1)) ∨
        (y ^ 3 = 1 ∧ y ≠ 1 ∧ x ^ 2 = 1 ∧ x ≠ 1) := by decide
    have class2 : ∀ x y : Equiv.Perm (Fin 3),
        ((x ^ 2 = 1 ∧ x ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ 1 ∧ x ≠ y) ∨
          (x ^ 3 = 1 ∧ x ≠ 1 ∧ y ^ 2 = 1 ∧ y ≠ 1)) → x * y ≠ y * x := by decide
    refine ⟨?_, ?_⟩
    · intro X
      rw [iff]
      constructor
      · rintro ⟨x, y, h, rfl⟩
        rcases class1 x y h with h' | h'
        · exact ⟨x, y, rfl, h'⟩
        · exact ⟨y, x, Set.pair_comm _ _, Or.inr h'⟩
      · rintro ⟨x, y, rfl, h⟩
        exact ⟨x, y, class2 x y h, rfl⟩
    · let F : Finset (Finset (Equiv.Perm (Fin 3))) :=
        (Finset.univ.powersetCard 2).filter (fun s => ∃ x ∈ s, ∃ y ∈ s, x * y ≠ y * x)
      have : {X : Set (Equiv.Perm (Fin 3)) | Irred X}
          = (fun s : Finset (Equiv.Perm (Fin 3)) => (s : Set (Equiv.Perm (Fin 3)))) '' (F : Set _) := by
        ext X
        simp only [Set.mem_ofPred_eq, iff, Set.mem_image]
        constructor
        · rintro ⟨x, y, h, rfl⟩
          have hxy : x ≠ y := fun e => h (by rw [e])
          refine ⟨{x, y}, ?_, by simp⟩
          rw [SetLike.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, Finset.card_pair hxy⟩, x, by simp, y, by simp, h⟩
        · rintro ⟨s, hs, rfl⟩
          rw [SetLike.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hs
          obtain ⟨⟨_, hc⟩, x, hx, y, hy, h⟩ := hs
          have hxy : x ≠ y := fun e => h (by rw [e])
          have : s = {x, y} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rcases Finset.mem_insert.1 hz with rfl | hz
              · exact hx
              · rw [Finset.mem_singleton.1 hz]; exact hy
            · rw [hc, Finset.card_pair hxy]
          exact ⟨x, y, h, by rw [this]; simp⟩
      rw [this, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
      decide +kernel
  · refine rank_eq_two (DihedralGroup.r 1) (DihedralGroup.sr 0) ?_
      ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩
    have mr : (DihedralGroup.r 1 : DihedralGroup 4) ∈ Subgroup.closure
        ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) :=
      Subgroup.subset_closure (by simp)
    have ms : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ Subgroup.closure
        ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) :=
      Subgroup.subset_closure (by simp)
    have words : ∀ g : DihedralGroup 4, ∃ i : Fin 4, g = DihedralGroup.r 1 ^ i.val ∨
        g = DihedralGroup.sr 0 * DihedralGroup.r 1 ^ i.val := by decide
    rw [eq_top_iff]
    intro g _
    obtain ⟨i, h | h⟩ := words g <;> rw [h]
    · exact pow_mem mr _
    · exact mul_mem ms (pow_mem mr _)
  · refine rank_eq_two (QuaternionGroup.a 1) (QuaternionGroup.xa 0) ?_
      ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩
    have mr : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈ Subgroup.closure
        ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup 2)) :=
      Subgroup.subset_closure (by simp)
    have ms : (QuaternionGroup.xa 0 : QuaternionGroup 2) ∈ Subgroup.closure
        ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup 2)) :=
      Subgroup.subset_closure (by simp)
    have words : ∀ g : QuaternionGroup 2, ∃ i : Fin 4, g = QuaternionGroup.a 1 ^ i.val ∨
        g = QuaternionGroup.xa 0 * QuaternionGroup.a 1 ^ i.val := by decide
    rw [eq_top_iff]
    intro g _
    obtain ⟨i, h | h⟩ := words g <;> rw [h]
    · exact pow_mem mr _
    · exact mul_mem ms (pow_mem mr _)
  · let E := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
    let e1 : E := Multiplicative.ofAdd (1, 0, 0)
    let e2 : E := Multiplicative.ofAdd (0, 1, 0)
    let e3 : E := Multiplicative.ofAdd (0, 0, 1)
    have h3 : Group.rank E ≤ 3 := by
      have gen : Subgroup.closure (({e1, e2, e3} : Finset E) : Set E) = ⊤ := by
        have m1 : e1 ∈ Subgroup.closure (({e1, e2, e3} : Finset E) : Set E) :=
          Subgroup.subset_closure (by simp)
        have m2 : e2 ∈ Subgroup.closure (({e1, e2, e3} : Finset E) : Set E) :=
          Subgroup.subset_closure (by simp)
        have m3 : e3 ∈ Subgroup.closure (({e1, e2, e3} : Finset E) : Set E) :=
          Subgroup.subset_closure (by simp)
        have words : ∀ g : E, ∃ i j k : Fin 2, g = e1 ^ i.val * e2 ^ j.val * e3 ^ k.val := by
          decide
        rw [eq_top_iff]
        intro g _
        obtain ⟨i, j, k, h⟩ := words g
        rw [h]
        exact mul_mem (mul_mem (pow_mem m1 _) (pow_mem m2 _)) (pow_mem m3 _)
      exact (Group.rank_le gen).trans Finset.card_le_three
    have h2 : ¬ Group.rank E ≤ 2 := by
      intro h
      obtain ⟨S, hS, hc⟩ := Group.rank_spec E
      rw [← hS] at h
      have two : ∃ x y : E, (S : Set E) ⊆ {x, y} := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact ⟨1, 1, by simp⟩
        have : (S.erase x).card ≤ 1 := by rw [Finset.card_erase_of_mem hx]; omega
        obtain ⟨y, hy⟩ := Finset.card_le_one_iff_subset_singleton.1 this
        refine ⟨x, y, fun z hz => ?_⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr (Finset.mem_singleton.1 (hy (Finset.mem_erase.2 ⟨hzx, hz⟩)))
      obtain ⟨x, y, hxy⟩ := two
      have sq : ∀ z : E, z * z = 1 := by decide
      have top : Subgroup.closure ({x, y} : Set E) = ⊤ := by
        rw [eq_top_iff, ← hc]; exact Subgroup.closure_mono hxy
      have := closure_pair x y (sq x) (sq y) (mul_comm _ _)
      rw [top] at this
      have no : ∀ x y : E, ∃ g : E, g ≠ 1 ∧ g ≠ x ∧ g ≠ y ∧ g ≠ x * y := by decide
      obtain ⟨g, g1, g2, g3, g4⟩ := no x y
      have : g ∈ ({1, x, y, x * y} : Set E) := this ▸ Set.mem_univ g
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h | h | h
      exacts [g1 h, g2 h, g3 h, g4 h]
    change Group.rank E = 3
    omega

end Arche.Lessons.Sol.L1.B18
