import Mathlib
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table
import Arche.Lessons.Astra.ClassificationOrder1.Branch
import Arche.Lessons.Astra.ClassificationOrder1.Structure
import Arche.Lessons.Catalogue.Sylow.OrderTwicePrime

/-! Certificates for worked solutions on normal subgroups (batch B43). -/

namespace Arche.Lessons.Sol.L1.B43

open Subgroup DihedralGroup QuaternionGroup Equiv
open scoped Pointwise

set_option maxRecDepth 100000
set_option synthInstance.maxSize 1024

/-! ### General lemmas -/

section General
variable {G : Type*} [Group G]

/-- Normality is transitive in `G`. -/
def IsT (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → ∀ K : Subgroup N, K.Normal → (K.map N.subtype).Normal

lemma normal_of_le_cyclic {N K : Subgroup G} [N.Normal] [IsCyclic N] (h : K ≤ N) : K.Normal := by
  refine ⟨fun k hk g => ?_⟩
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic (MulAut.conjNormal (H := N) g).toMonoidHom
  have := congrArg (Subtype.val) (hm ⟨k, h hk⟩)
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conjNormal_apply,
    SubgroupClass.coe_zpow] at this
  rw [this]; exact zpow_mem hk m

lemma isT_of_comm (h : ∀ a b : G, a * b = b * a) : IsT G := by
  intro N _ K _
  refine ⟨fun x hx g => ?_⟩
  rw [h g x, mul_inv_cancel_right]; exact hx

lemma isT_of_cyclic_proper (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → IsCyclic N) : IsT G := by
  intro N hN K hK
  by_cases t : N = ⊤
  · subst t
    exact hK.map _ (fun x => ⟨⟨x, mem_top x⟩, rfl⟩)
  · have := h N hN t
    exact normal_of_le_cyclic (N := N) (map_subtype_le K)

lemma isT_of_surjective {H : Type*} [Group H] (f : G →* H) (hf : Function.Surjective f)
    (h : IsT G) : IsT H := by
  intro N hN K hK
  let g : N.comap f →* N := f.subgroupComap N
  have hg : Function.Surjective g := f.subgroupComap_surjective N hf
  have key := (h (N.comap f) (hN.comap f) (K.comap g) (hK.comap g)).map f hf
  have e : ((K.comap g).map (N.comap f).subtype).map f = K.map N.subtype := by
    rw [map_map]
    have : f.comp (N.comap f).subtype = N.subtype.comp g := rfl
    rw [this, ← map_map, map_comap_eq_self_of_surjective hg]
  rwa [e] at key

lemma isT_congr {H : Type*} [Group H] (e : G ≃* H) : IsT G ↔ IsT H :=
  ⟨isT_of_surjective e.toMonoidHom e.surjective,
    isT_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

lemma not_isT {N : Subgroup G} [N.Normal] (ab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {k g : G} (hk : k ∈ N) (h : g * k * g⁻¹ ∉ zpowers k) : ¬ IsT G := by
  intro t
  have hK : ((zpowers k).subgroupOf N).Normal := by
    refine ⟨fun x hx y => ?_⟩
    have : y * x * y⁻¹ = x := by
      apply Subtype.ext
      change (y : G) * x * (y : G)⁻¹ = x
      rw [ab _ y.2 _ x.2, mul_inv_cancel_right]
    rwa [this]
  have := t N inferInstance _ hK
  rw [map_subgroupOf_eq_of_le (zpowers_le.mpr hk)] at this
  exact h (this.conj_mem k (mem_zpowers k) g)

/-- A finite set closed under the operations, stable under conjugation. -/
def NormalSet [Fintype G] [DecidableEq G] (S : Finset G) : Prop :=
  (1 : G) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ (∀ x ∈ S, x⁻¹ ∈ S) ∧
    ∀ g : G, ∀ x ∈ S, g * x * g⁻¹ ∈ S

instance [Fintype G] [DecidableEq G] (S : Finset G) : Decidable (NormalSet S) := by
  unfold NormalSet; infer_instance

/-- `L` is the complete list of the normal subgroups of `G`. -/
def Table (L : Finset (Finset G)) : Prop :=
  ∀ N : Subgroup G, N.Normal ↔ ∃ S ∈ L, (N : Set G) = ↑S

def ofSet [Fintype G] [DecidableEq G] (S : Finset G) (h : NormalSet S) : Subgroup G where
  carrier := ↑S
  one_mem' := h.1
  mul_mem' := fun a b => h.2.1 _ a _ b
  inv_mem' := fun a => h.2.2.1 _ a

lemma ofSet_normal [Fintype G] [DecidableEq G] (S : Finset G) (h : NormalSet S) :
    (ofSet S h).Normal :=
  ⟨fun x hx g => h.2.2.2 g x hx⟩

lemma table_of [Fintype G] [DecidableEq G] {k : ℕ} (reps : Fin k → G)
    (cls : Fin k → Finset G) (hcls : ∀ i, Finset.univ.image (fun c : G => c * reps i * c⁻¹) = cls i)
    (cover : ∀ g : G, ∃ i, g ∈ cls i) (L : Finset (Finset G))
    (all : ∀ T : Finset (Fin k),
      let U := T.biUnion cls
      (1 : G) ∈ U → (∀ x ∈ U, ∀ y ∈ U, x * y ∈ U) → U ∈ L)
    (good : ∀ S ∈ L, NormalSet S) : Table L := by
  classical
  intro N
  constructor
  · intro hN
    let T := Finset.univ.filter (fun i => reps i ∈ N)
    let U := T.biUnion cls
    have hU : ∀ x, x ∈ U ↔ x ∈ N := by
      intro x
      simp only [U, T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        ← hcls, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, c, rfl⟩
        exact hN.conj_mem _ hi c
      · intro hx
        obtain ⟨i, hi⟩ := cover x
        rw [← hcls, Finset.mem_image] at hi
        obtain ⟨c, -, hc⟩ := hi
        refine ⟨i, ?_, c, hc⟩
        have := hN.conj_mem _ hx c⁻¹
        rw [← hc] at this
        simpa [mul_assoc] using this
    refine ⟨U, all T ((hU 1).2 N.one_mem) (fun x hx y hy => (hU _).2
      (N.mul_mem ((hU x).1 hx) ((hU y).1 hy))), ?_⟩
    ext x; simp [hU]
  · rintro ⟨S, hS, e⟩
    have : N = ofSet S (good S hS) := SetLike.coe_injective e
    rw [this]; exact ofSet_normal _ _

lemma table_back [Fintype G] [DecidableEq G] (L : Finset (Finset G)) (good : ∀ S ∈ L, NormalSet S)
    (N : Subgroup G) : (∃ S ∈ L, (N : Set G) = ↑S) → N.Normal := by
  rintro ⟨S, hS, e⟩
  have : N = ofSet S (good S hS) := SetLike.coe_injective e
  rw [this]; exact ofSet_normal _ _

lemma class_union [Fintype G] [DecidableEq G] {k : ℕ} (reps : Fin k → G) (cls : Fin k → Finset G)
    (hcls : ∀ i, Finset.univ.image (fun c : G => c * reps i * c⁻¹) = cls i)
    (cover : ∀ g : G, ∃ i, g ∈ cls i) (N : Subgroup G) (hN : N.Normal) [DecidablePred (· ∈ N)]
    (x : G) : x ∈ (Finset.univ.filter (fun i => reps i ∈ N)).biUnion cls ↔ x ∈ N := by
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, ← hcls,
    Finset.mem_image]
  constructor
  · rintro ⟨i, hi, c, rfl⟩
    exact hN.conj_mem _ hi c
  · intro hx
    obtain ⟨i, hi⟩ := cover x
    rw [← hcls, Finset.mem_image] at hi
    obtain ⟨c, -, hc⟩ := hi
    refine ⟨i, ?_, c, hc⟩
    have := hN.conj_mem _ hx c⁻¹
    rw [← hc] at this
    simpa [mul_assoc] using this

lemma class_rule [Fintype G] [DecidableEq G] {k : ℕ} (reps : Fin k → G) (cls : Fin k → Finset G)
    (hcls : ∀ i, Finset.univ.image (fun c : G => c * reps i * c⁻¹) = cls i)
    (N : Subgroup G) (hN : N.Normal) [DecidablePred (· ∈ N)] (i j l : Fin k)
    (h : ∃ x ∈ cls i, ∃ y ∈ cls j, x * y ∈ cls l)
    (hi : i ∈ Finset.univ.filter (fun i => reps i ∈ N))
    (hj : j ∈ Finset.univ.filter (fun i => reps i ∈ N)) :
    l ∈ Finset.univ.filter (fun i => reps i ∈ N) := by
  have mem : ∀ i, reps i ∈ N → ∀ x ∈ cls i, x ∈ N := by
    intro i hi x hx
    rw [← hcls, Finset.mem_image] at hx
    obtain ⟨c, -, rfl⟩ := hx
    exact hN.conj_mem _ hi c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
  obtain ⟨x, hx, y, hy, hz⟩ := h
  have m := N.mul_mem (mem i hi x hx) (mem j hj y hy)
  rw [← hcls, Finset.mem_image] at hz
  obtain ⟨c, -, hc⟩ := hz
  have := hN.conj_mem _ m c⁻¹
  rw [← hc] at this
  simpa [mul_assoc] using this

def IsMinNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

def IsMaxNormal (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊤ ∧ ∀ K : Subgroup G, K.Normal → N ≤ K → K = N ∨ K = ⊤

lemma minmax [Fintype G] [DecidableEq G] {L : Finset (Finset G)} (t : Table L)
    (good : ∀ S ∈ L, NormalSet S) (mins maxs : Finset (Finset G))
    (hmin : L.filter (fun S => S ≠ {1} ∧ ∀ K ∈ L, K ⊆ S → K = {1} ∨ K = S) = mins)
    (hmax : L.filter (fun S => S ≠ Finset.univ ∧ ∀ K ∈ L, S ⊆ K → K = S ∨ K = Finset.univ) = maxs) :
    (∀ N : Subgroup G, IsMinNormal N ↔ ∃ S ∈ mins, (N : Set G) = ↑S) ∧
    (∀ N : Subgroup G, IsMaxNormal N ↔ ∃ S ∈ maxs, (N : Set G) = ↑S) := by
  have eqc : ∀ (A B : Subgroup G) (S T : Finset G), (A : Set G) = S → (B : Set G) = T →
      (A = B ↔ S = T) := by
    intro A B S T a b
    rw [← SetLike.coe_set_eq, a, b, Finset.coe_inj]
  have lec : ∀ (A B : Subgroup G) (S T : Finset G), (A : Set G) = S → (B : Set G) = T →
      (A ≤ B ↔ S ⊆ T) := by
    intro A B S T a b
    rw [← SetLike.coe_subset_coe, a, b, Finset.coe_subset]
  have bot : ((⊥ : Subgroup G) : Set G) = (({1} : Finset G) : Set G) := by simp
  have top : ((⊤ : Subgroup G) : Set G) = ((Finset.univ : Finset G) : Set G) := by simp
  have sub : ∀ K ∈ L, ∃ A : Subgroup G, A.Normal ∧ (A : Set G) = ↑K :=
    fun K hK => ⟨ofSet K (good K hK), ofSet_normal _ _, rfl⟩
  subst hmin hmax
  constructor
  · intro N
    constructor
    · rintro ⟨n, ne, m⟩
      obtain ⟨S, hS, e⟩ := (t N).1 n
      refine ⟨S, Finset.mem_filter.2 ⟨hS, fun h => ne ((eqc _ _ _ _ e bot).2 h), ?_⟩, e⟩
      intro K hK le
      obtain ⟨A, a, ea⟩ := sub K hK
      rcases m A a ((lec _ _ _ _ ea e).2 le) with h | h
      · exact .inl ((eqc _ _ _ _ ea bot).1 h)
      · exact .inr ((eqc _ _ _ _ ea e).1 h)
    · rintro ⟨S, hS, e⟩
      obtain ⟨hS, ne, m⟩ := Finset.mem_filter.1 hS
      refine ⟨(t N).2 ⟨S, hS, e⟩, fun h => ne ((eqc _ _ _ _ e bot).1 h), ?_⟩
      intro K k le
      obtain ⟨T, hT, eK⟩ := (t K).1 k
      rcases m T hT ((lec _ _ _ _ eK e).1 le) with h | h
      · exact .inl ((eqc _ _ _ _ eK bot).2 h)
      · exact .inr ((eqc _ _ _ _ eK e).2 h)
  · intro N
    constructor
    · rintro ⟨n, ne, m⟩
      obtain ⟨S, hS, e⟩ := (t N).1 n
      refine ⟨S, Finset.mem_filter.2 ⟨hS, fun h => ne ((eqc _ _ _ _ e top).2 h), ?_⟩, e⟩
      intro K hK le
      obtain ⟨A, a, ea⟩ := sub K hK
      rcases m A a ((lec _ _ _ _ e ea).2 le) with h | h
      · exact .inl ((eqc _ _ _ _ ea e).1 h)
      · exact .inr ((eqc _ _ _ _ ea top).1 h)
    · rintro ⟨S, hS, e⟩
      obtain ⟨hS, ne, m⟩ := Finset.mem_filter.1 hS
      refine ⟨(t N).2 ⟨S, hS, e⟩, fun h => ne ((eqc _ _ _ _ e top).1 h), ?_⟩
      intro K k le
      obtain ⟨T, hT, eK⟩ := (t K).1 k
      rcases m T hT ((lec _ _ _ _ e eK).1 le) with h | h
      · exact .inl ((eqc _ _ _ _ eK e).2 h)
      · exact .inr ((eqc _ _ _ _ eK top).2 h)

/-- A cyclic group cannot contain two distinct involutions. -/
lemma not_cyclic {N : Subgroup G} {a b : G} (ha : a ∈ N) (hb : b ∈ N) (a2 : a ^ 2 = 1)
    (b2 : b ^ 2 = 1) (a1 : a ≠ 1) (b1 : b ≠ 1) (ab : a ≠ b) : ¬ IsCyclic N := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  have key : ∀ x : N, (x : G) ^ 2 = 1 → (x : G) ≠ 1 → ∀ y : N, (y : G) ^ 2 = 1 → (y : G) ≠ 1 →
      (x : G) = y := by
    intro x x2 x1 y y2 y1
    have o : ∀ z : N, (z : G) ^ 2 = 1 → (z : G) ≠ 1 → orderOf z = 2 := by
      intro z z2 z1
      rw [← Subgroup.orderOf_coe]; exact orderOf_eq_prime z2 z1
    have half : ∀ z : N, orderOf z = 2 → ∃ m : ℤ, g ^ m = z ∧ g ^ (2 * m) = 1 := by
      intro z oz
      obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (hg z)
      refine ⟨m, hm, ?_⟩
      have : z ^ (2 : ℤ) = 1 := by
        rw [zpow_ofNat, ← oz]; exact pow_orderOf_eq_one z
      rwa [← hm, ← zpow_mul, mul_comm] at this
    obtain ⟨m, hm, m2⟩ := half x (o x x2 x1)
    obtain ⟨n, hn, n2⟩ := half y (o y y2 y1)
    have hm1 : g ^ m ≠ 1 := fun e => x1 (by rw [← hm, e]; rfl)
    have hn1 : g ^ n ≠ 1 := fun e => y1 (by rw [← hn, e]; rfl)
    rw [ne_eq, ← orderOf_dvd_iff_zpow_eq_one] at hm1 hn1
    rw [← orderOf_dvd_iff_zpow_eq_one] at m2 n2
    have odd : ∀ j : ℤ, (orderOf g : ℤ) ∣ 2 * j → ¬ (orderOf g : ℤ) ∣ j →
        ∃ t u : ℤ, t = 2 * u + 1 ∧ 2 * j = orderOf g * t := by
      rintro j ⟨t, ht⟩ nd
      rcases Int.even_or_odd' t with ⟨u, rfl | rfl⟩
      · exact (nd ⟨u, mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by rw [ht]; ring)⟩).elim
      · exact ⟨_, u, rfl, ht⟩
    have : g ^ (m - n) = 1 := by
      rw [← orderOf_dvd_iff_zpow_eq_one]
      obtain ⟨t, u, ht, e⟩ := odd m m2 hm1
      obtain ⟨t', u', ht', e'⟩ := odd n n2 hn1
      refine ⟨u - u', mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_⟩
      rw [mul_sub, e, e', ht, ht']; ring
    rw [zpow_sub, mul_inv_eq_one] at this
    rw [← hm, ← hn, this]
  exact ab (key ⟨a, ha⟩ a2 a1 ⟨b, hb⟩ b2 b1)

end General

/-! ### Dihedral groups -/

section Dihedral
variable {n : ℕ}

lemma dcomm (g k : DihedralGroup n) : ∃ c : ZMod n, g * k * g⁻¹ * k⁻¹ = r (2 * c) := by
  rcases g with a | a <;> rcases k with b | b <;>
    simp only [inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]
  · exact ⟨0, by congr 1; ring⟩
  · exact ⟨a, by congr 1; ring⟩
  · exact ⟨-b, by congr 1; ring⟩
  · exact ⟨b - a, by congr 1; ring⟩

lemma r_mem {K : Subgroup (DihedralGroup n)} {a : ZMod n} (h : r a ∈ K) (c : ZMod n) :
    r (a * c) ∈ K := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
  have : (r a) ^ m = r (a * (m : ZMod n)) := r_zpow a m
  rw [← this]; exact zpow_mem h m

lemma normal_of_r2 {K : Subgroup (DihedralGroup n)} (h : r 2 ∈ K) : K.Normal := by
  refine ⟨fun k hk g => ?_⟩
  obtain ⟨c, hc⟩ := dcomm g k
  have := K.mul_mem (r_mem h c) hk
  rwa [← hc, inv_mul_cancel_right] at this

lemma rot_cyclic : IsCyclic (zpowers (r 1 : DihedralGroup n)) ∧
    (zpowers (r 1 : DihedralGroup n)).Normal := by
  refine ⟨inferInstance, ⟨fun x hx g => ?_⟩⟩
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hx
  rw [r_one_zpow, mem_zpowers_iff]
  rcases g with a | a
  · exact ⟨m, by simp [r_one_zpow]⟩
  · refine ⟨-m, ?_⟩
    rw [r_one_zpow, sr_mul_r, inv_sr, sr_mul_sr]
    congr 1; push_cast; ring

lemma le_rot {K : Subgroup (DihedralGroup n)} (h : ∀ i, sr i ∉ K) : K ≤ zpowers (r 1) := by
  intro x hx
  rcases x with a | a
  · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    exact mem_zpowers_iff.2 ⟨m, r_one_zpow m⟩
  · exact absurd hx (h a)

lemma r2_of_sr {N : Subgroup (DihedralGroup n)} [N.Normal] {i : ZMod n} (h : sr i ∈ N) :
    r 2 ∈ N := by
  have c := (inferInstance : N.Normal).conj_mem _ h (r 1)
  have := N.inv_mem (N.mul_mem h c)
  simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr] at this
  convert this using 2; ring

lemma isT_dihedral (h : ¬ 4 ∣ n) : IsT (DihedralGroup n) := by
  intro N hN K hK
  have rc := (rot_cyclic (n := n))
  have := rc.1
  have := rc.2
  by_cases hs : ∀ i, sr i ∉ N
  · have : IsCyclic N := isCyclic_of_le (le_rot hs)
    exact normal_of_le_cyclic (N := N) (map_subtype_le K)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  have h2 : r 2 ∈ N := r2_of_sr hi
  by_cases ks : ∀ j, sr j ∉ K.map N.subtype
  · exact normal_of_le_cyclic (le_rot ks)
  push Not at ks
  obtain ⟨j, hj⟩ := ks
  obtain ⟨x, hx, ex⟩ := hj
  have hjN : sr j ∈ N := ex ▸ x.2
  have h4 : r 4 ∈ K.map N.subtype := by
    have c := hK.conj_mem x hx ⟨r 2, h2⟩
    have m := K.inv_mem (K.mul_mem hx c)
    refine ⟨_, m, ?_⟩
    have ex' : (x : DihedralGroup n) = sr j := ex
    change ((x : DihedralGroup n) * (r 2 * (x : DihedralGroup n) * (r 2)⁻¹))⁻¹ = r 4
    rw [ex']
    simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr, inv_r]
    congr 1; ring
  have key : ∃ m : ℕ, (4 : ZMod n) * m = 2 := by
    have : n % 2 = 1 ∨ n % 4 = 2 := by omega
    rcases this with o | o
    · refine ⟨(n + 1) / 2, ?_⟩
      have e : 4 * ((n + 1) / 2) = n * 2 + 2 := by omega
      have := congrArg (fun t : ℕ => (t : ZMod n)) e
      simpa using this
    · refine ⟨(n / 2 + 1) / 2, ?_⟩
      have e : 4 * ((n / 2 + 1) / 2) = n + 2 := by omega
      have := congrArg (fun t : ℕ => (t : ZMod n)) e
      simpa using this
  obtain ⟨m, hm⟩ := key
  apply normal_of_r2
  have := r_mem h4 (m : ZMod n)
  rwa [hm] at this

def red (h : 4 ∣ n) : DihedralGroup n →* DihedralGroup 4 where
  toFun
    | .r x => .r (ZMod.castHom h (ZMod 4) x)
    | .sr x => .sr (ZMod.castHom h (ZMod 4) x)
  map_one' := by
    change r (ZMod.castHom h (ZMod 4) 0) = r 0
    rw [map_zero]
  map_mul' := by
    rintro (a | a) (b | b) <;> simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub]

lemma red_surj (h : 4 ∣ n) : Function.Surjective (red h) := by
  rintro (a | a) <;> obtain ⟨b, rfl⟩ := ZMod.castHom_surjective h a
  exacts [⟨r b, rfl⟩, ⟨sr b, rfl⟩]

end Dihedral

/-! ### The normal subgroups of the small groups -/

abbrev D4 := DihedralGroup 4
abbrev D6 := DihedralGroup 6
abbrev Q8 := QuaternionGroup 2
abbrev A4 := alternatingGroup (Fin 4)
abbrev S4 := Perm (Fin 4)

def LD4 : Finset (Finset D4) :=
  {{r 0}, {r 0, r 2}, {r 0, r 1, r 2, r 3}, {r 0, r 2, sr 0, sr 2}, {r 0, r 2, sr 1, sr 3},
    Finset.univ}

lemma tD4 : Table LD4 ∧ ∀ S ∈ LD4, NormalSet S := by
  have good : ∀ S ∈ LD4, NormalSet S := by decide +kernel
  exact ⟨table_of ![r 0, r 2, r 1, sr 0, sr 1]
    ![{r 0}, {r 2}, {r 1, r 3}, {sr 0, sr 2}, {sr 1, sr 3}]
    (by decide +kernel) (by decide +kernel) _ (by decide +kernel) good, good⟩

def LQ8 : Finset (Finset Q8) :=
  {{a 0}, {a 0, a 2}, {a 0, a 1, a 2, a 3}, {a 0, a 2, xa 0, xa 2}, {a 0, a 2, xa 1, xa 3},
    Finset.univ}

lemma tQ8 : Table LQ8 ∧ ∀ S ∈ LQ8, NormalSet S := by
  have good : ∀ S ∈ LQ8, NormalSet S := by decide +kernel
  exact ⟨table_of ![a 0, a 2, a 1, xa 0, xa 1]
    ![{a 0}, {a 2}, {a 1, a 3}, {xa 0, xa 2}, {xa 1, xa 3}]
    (by decide +kernel) (by decide +kernel) _ (by decide +kernel) good, good⟩

def LD6 : Finset (Finset D6) :=
  {{r 0}, {r 0, r 3}, {r 0, r 2, r 4}, {r 0, r 1, r 2, r 3, r 4, r 5},
    {r 0, r 2, r 4, sr 0, sr 2, sr 4}, {r 0, r 2, r 4, sr 1, sr 3, sr 5}, Finset.univ}

lemma tD6 : Table LD6 ∧ ∀ S ∈ LD6, NormalSet S := by
  have good : ∀ S ∈ LD6, NormalSet S := by decide +kernel
  exact ⟨table_of ![r 0, r 3, r 2, r 1, sr 0, sr 1]
    ![{r 0}, {r 3}, {r 2, r 4}, {r 1, r 5}, {sr 0, sr 2, sr 4}, {sr 1, sr 3, sr 5}]
    (by decide +kernel) (by decide +kernel) _ (by decide +kernel) good, good⟩

/-- The Klein four-group inside `A₄`. -/
def VA : Finset A4 := Finset.univ.filter (fun g => g * g = 1)
def V4 : Finset S4 := Finset.univ.filter (fun g => g * g = 1 ∧ Perm.sign g = 1)
def A4s : Finset S4 := Finset.univ.filter (fun g => Perm.sign g = 1)

def al (p : S4) (h : Perm.sign p = 1 := by decide) : A4 := ⟨p, Perm.mem_alternatingGroup.2 h⟩

def LA4 : Finset (Finset A4) := {{1}, VA, VA, Finset.univ}

lemma tA4 : Table LA4 ∧ ∀ S ∈ LA4, NormalSet S := by
  have good : ∀ S ∈ LA4, NormalSet S := by decide +kernel
  exact ⟨table_of ![al (1), al (swap 1 2 * swap 2 3), al (swap 1 2 * swap 1 3), al (swap 0 1 * swap 2 3)]
    ![{al (1)}, {al (swap 1 2 * swap 2 3), al (swap 0 1 * swap 1 3), al (swap 0 1 * swap 0 2), al (swap 0 2 * swap 0 3)}, {al (swap 1 2 * swap 1 3), al (swap 0 1 * swap 1 2), al (swap 0 2 * swap 2 3), al (swap 0 1 * swap 0 3)}, {al (swap 0 1 * swap 2 3), al (swap 0 2 * swap 1 3), al (swap 0 3 * swap 1 2)}]
    (by decide +kernel) (by decide +kernel) _ (by decide +kernel) good, good⟩

def LS4 : Finset (Finset S4) := {{1}, V4, A4s, Finset.univ}

def S4cls : Fin 5 → Finset S4 :=
  ![{1}, {swap 2 3, swap 1 2, swap 1 3, swap 0 1, swap 0 2, swap 0 3}, {swap 1 2 * swap 2 3, swap 1 2 * swap 1 3, swap 0 1 * swap 1 2, swap 0 1 * swap 1 3, swap 0 1 * swap 0 2, swap 0 2 * swap 2 3, swap 0 1 * swap 0 3, swap 0 2 * swap 0 3}, {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}, {swap 0 1 * swap 1 2 * swap 2 3, swap 0 1 * swap 1 2 * swap 1 3, swap 0 1 * swap 0 2 * swap 2 3, swap 0 1 * swap 0 2 * swap 1 3, swap 0 1 * swap 0 2 * swap 0 3, swap 0 1 * swap 0 3 * swap 1 2}]

lemma goodS4 : ∀ S ∈ LS4, NormalSet S := by
  intro S hS
  simp only [LS4, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  · refine ⟨Finset.mem_singleton_self _, ?_, ?_, ?_⟩
    · intro x hx y hy; rw [Finset.mem_singleton] at *; rw [hx, hy, mul_one]
    · intro x hx; rw [Finset.mem_singleton] at *; rw [hx, inv_one]
    · intro g x hx; rw [Finset.mem_singleton] at *; rw [hx, mul_one, mul_inv_cancel]
  · have m : ∀ x : S4, x ∈ V4 ↔ x * x = 1 ∧ Perm.sign x = 1 := fun x => by
      simp only [V4, Finset.mem_filter, Finset.mem_univ, true_and]
    have e : V4 = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} := by
      decide +kernel
    refine ⟨(m 1).2 (by simp), ?_, ?_, ?_⟩
    · have : ∀ x ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} : Finset S4),
          ∀ y ∈ ({1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} : Finset S4),
          x * y * (x * y) = 1 := by decide +kernel
      intro x hx y hy
      refine (m _).2 ⟨this x (e ▸ hx) y (e ▸ hy), ?_⟩
      rw [map_mul, ((m x).1 hx).2, ((m y).1 hy).2, mul_one]
    · intro x hx
      rw [inv_eq_of_mul_eq_one_right ((m x).1 hx).1]; exact hx
    · intro g x hx
      refine (m _).2 ⟨?_, ?_⟩
      · have : g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
        rw [this, ((m x).1 hx).1, mul_one, mul_inv_cancel]
      · rw [map_mul, map_mul, map_inv, ((m x).1 hx).2, mul_one, mul_inv_cancel]
  · have m : ∀ x : S4, x ∈ A4s ↔ Perm.sign x = 1 := fun x => by
      simp only [A4s, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(m 1).2 (map_one _), ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [m] at *; rw [map_mul, hx, hy, mul_one]
    · intro x hx
      rw [m] at *; rw [map_inv, hx, inv_one]
    · intro g x hx
      rw [m] at *; rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]
  · exact ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _,
      fun _ _ _ => Finset.mem_univ _⟩

lemma tS4 : Table LS4 ∧ ∀ S ∈ LS4, NormalSet S := by
  have good : ∀ S ∈ LS4, NormalSet S := goodS4
  have hcls : ∀ i, Finset.univ.image (fun c : S4 => c * (![1, swap 2 3, swap 1 2 * swap 2 3, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2 * swap 2 3] : Fin 5 → S4) i * c⁻¹)
      = S4cls i := by decide +kernel
  refine ⟨fun N => ⟨fun hN => ?_, table_back LS4 good N⟩, good⟩
  classical
  let T := Finset.univ.filter (fun i => (![1, swap 2 3, swap 1 2 * swap 2 3, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2 * swap 2 3] : Fin 5 → S4) i ∈ N)
  have hU := class_union (![1, swap 2 3, swap 1 2 * swap 2 3, swap 0 1 * swap 2 3, swap 0 1 * swap 1 2 * swap 2 3] : Fin 5 → S4) S4cls hcls (by decide +kernel) N hN
  have r : ∀ i j k : Fin 5, (∃ x ∈ S4cls i, ∃ y ∈ S4cls j, x * y ∈ S4cls k) →
      i ∈ T → j ∈ T → k ∈ T := fun i j k h => class_rule _ S4cls hcls N hN i j k h
  have z : (0 : Fin 5) ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, N.one_mem⟩
  have rules : (1 ∈ T → 1 ∈ T → 2 ∈ T) ∧ (1 ∈ T → 1 ∈ T → 3 ∈ T) ∧ (1 ∈ T → 2 ∈ T → 4 ∈ T) ∧ (2 ∈ T → 2 ∈ T → 3 ∈ T) ∧ (4 ∈ T → 4 ∈ T → 2 ∈ T) ∧ (2 ∈ T → 4 ∈ T → 1 ∈ T) :=
    ⟨r 1 1 2 (by decide +kernel), r 1 1 3 (by decide +kernel), r 1 2 4 (by decide +kernel), r 2 2 3 (by decide +kernel), r 4 4 2 (by decide +kernel), r 2 4 1 (by decide +kernel)⟩
  have fin : ∀ T : Finset (Fin 5), (0 : Fin 5) ∈ T → (1 ∈ T → 1 ∈ T → 2 ∈ T) → (1 ∈ T → 1 ∈ T → 3 ∈ T) → (1 ∈ T → 2 ∈ T → 4 ∈ T) → (2 ∈ T → 2 ∈ T → 3 ∈ T) → (4 ∈ T → 4 ∈ T → 2 ∈ T) → (2 ∈ T → 4 ∈ T → 1 ∈ T) →
      T.biUnion S4cls ∈ LS4 := by decide +kernel
  exact ⟨_, fin T z rules.1 rules.2.1 rules.2.2.1 rules.2.2.2.1 rules.2.2.2.2.1 rules.2.2.2.2.2, by ext x; exact (hU x).symm⟩

lemma notT_D4 : ¬ IsT D4 := by
  have good := tD4.2 {r 0, r 2, sr 0, sr 2} (by decide)
  have := ofSet_normal _ good
  refine not_isT (N := ofSet _ good) ?_ (k := sr 0) (g := r 1) ?_ ?_
  · have : ∀ x ∈ ({r 0, r 2, sr 0, sr 2} : Finset D4), ∀ y ∈ ({r 0, r 2, sr 0, sr 2} : Finset D4),
        x * y = y * x := by decide
    exact this
  · change sr 0 ∈ ({r 0, r 2, sr 0, sr 2} : Finset D4); decide
  · rw [← SetLike.mem_coe, coe_zpowers]
    rintro ⟨m, hm⟩
    have two : (sr 0 : D4) ^ (2 : ℤ) = 1 := by decide
    have : ∀ x ∈ zpowers (sr 0 : D4), x = 1 ∨ x = sr 0 := by
      intro x hx
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hx
      rcases Int.even_or_odd' j with ⟨t, rfl | rfl⟩
      · left; rw [zpow_mul, two, one_zpow]
      · right; rw [zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one]
    rcases this _ ⟨m, hm⟩ with h | h <;> revert h <;> decide

lemma mem_zp2 {G : Type*} [Group G] {k x : G} (h : k ^ 2 = 1) (hx : x ∈ zpowers k) :
    x = 1 ∨ x = k := by
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hx
  have two : k ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, h]
  rcases Int.even_or_odd' j with ⟨t, rfl | rfl⟩
  · left; rw [zpow_mul, two, one_zpow]
  · right; rw [zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one]

lemma notT_A4 : ¬ IsT A4 := by
  have good := tA4.2 VA (by simp [LA4])
  have := ofSet_normal _ good
  let k : A4 := al (swap 0 1 * swap 2 3)
  let g : A4 := al (swap 0 1 * swap 1 2)
  refine not_isT (N := ofSet _ good) ?_ (k := k) (g := g) ?_ ?_
  · have : ∀ x ∈ VA, ∀ y ∈ VA, x * y = y * x := by decide +kernel
    exact this
  · change k ∈ VA; decide +kernel
  · intro h
    have k2 : k ^ 2 = 1 := by decide +kernel
    rcases mem_zp2 k2 h with e | e <;> revert e <;> decide +kernel

lemma notT_S4 : ¬ IsT S4 := by
  have good := tS4.2 V4 (by simp [LS4])
  have := ofSet_normal _ good
  refine not_isT (N := ofSet _ good) ?_ (k := swap 0 1 * swap 2 3) (g := swap 1 2) ?_ ?_
  · have : ∀ x ∈ V4, ∀ y ∈ V4, x * y = y * x := by decide +kernel
    exact this
  · change _ ∈ V4; decide +kernel
  · intro h
    rcases mem_zp2 (by decide) h with e | e <;> revert e <;> decide

/-! ### normal-subgroups 02 to 06 -/

/-- `x.grp.cosets.normal-subgroups.02.solution` -/
theorem ns02 :
    (∀ N : Subgroup D4, N.Normal ↔ ∃ S ∈ LD4, (N : Set D4) = ↑S) ∧ LD4.card = 6 ∧
    (∀ S ∈ LD4, ∃ N : Subgroup D4, (N : Set D4) = ↑S) ∧
    (∀ x ∈ ({sr 0, sr 2, sr 1, sr 3} : Finset D4), ¬ (zpowers x).Normal) ∧
    (∀ N : Subgroup Q8, N.Normal) ∧
    (∀ N : Subgroup Q8, ∃ S ∈ LQ8, (N : Set Q8) = ↑S) ∧
    (∀ S ∈ LQ8, ∃ N : Subgroup Q8, (N : Set Q8) = ↑S) ∧ LQ8.card = 6 := by
  have all : ∀ N : Subgroup Q8, N.Normal := by
    intro N
    refine ⟨fun x hx g => ?_⟩
    have key : ∀ g x : Q8, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x ^ 3 := by decide
    rcases key g x with h | h <;> rw [h]
    · exact hx
    · exact pow_mem hx 3
  refine ⟨tD4.1, by decide, fun S hS => ⟨ofSet S (tD4.2 S hS), rfl⟩, ?_, all, fun N => (tQ8.1 N).1 (all N),
    fun S hS => ⟨ofSet S (tQ8.2 S hS), rfl⟩, by decide⟩
  intro x hx h
  have two : ∀ x ∈ ({sr 0, sr 2, sr 1, sr 3} : Finset D4), x ^ 2 = 1 ∧ x ≠ 1 ∧
      r 1 * x * (r 1)⁻¹ ≠ x ∧ r 1 * x * (r 1)⁻¹ ≠ 1 := by decide
  obtain ⟨x2, _, c1, c2⟩ := two x hx
  rcases mem_zp2 x2 (h.conj_mem x (mem_zpowers x) (r 1)) with e | e
  exacts [c2 e, c1 e]

lemma q8_normal (N : Subgroup Q8) : N.Normal := ns02.2.2.2.2.1 N

lemma two_central {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal] (h2 : Nat.card N = 2)
    {n : G} (hn : n ∈ N) (g : G) : g * n = n * g := by
  by_cases n1 : n = 1
  · rw [n1, mul_one, one_mul]
  have c := hN.conj_mem n hn g
  have : g * n * g⁻¹ = n := by
    have c1 : g * n * g⁻¹ ≠ 1 := fun e => n1 (conj_eq_one_iff.1 e)
    obtain ⟨y, -, u⟩ := (Nat.card_eq_two_iff' (1 : N)).1 h2
    have p := u ⟨_, c⟩ (fun e => c1 (congrArg Subtype.val e))
    have q := u ⟨n, hn⟩ (fun e => n1 (congrArg Subtype.val e))
    exact congrArg Subtype.val (p.trans q.symm)
  exact mul_inv_eq_iff_eq_mul.1 this

lemma comm_lt_six {G : Type*} [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with e | e | e | e | e
  · have := (Nat.card_eq_one_iff_unique.1 e).1
    exact Subsingleton.elim _ _
  · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩; have := isCyclic_of_prime_card (p := 2) e
    exact IsCyclic.commGroup.mul_comm a b
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩; have := isCyclic_of_prime_card (p := 3) e
    exact IsCyclic.commGroup.mul_comm a b
  · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [e]; norm_num)
    exact this.is_comm.comm a b
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩; have := isCyclic_of_prime_card (p := 5) e
    exact IsCyclic.commGroup.mul_comm a b

lemma card_s3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `x.grp.cosets.normal-subgroups.03.solution` -/
theorem ns03 :
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G), N.Normal → ∀ g : G, ∀ n ∈ N, g * n = n * g) ∧
    (¬ ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.Normal) → ∀ a b : G, a * b = b * a) ∧
    (¬ ∀ (G : Type) [Group G] (A : Subgroup G), A.Normal → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
        ∀ a ∈ A, ∀ g : G, a * g = g * a) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), N.Normal → Nat.card N = 2 →
        ∀ n ∈ N, ∀ g : G, g * n = n * g) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    Nat.card (Perm (Fin 3)) = 6 ∧
    (∀ n : ℕ, 3 ≤ n → (zpowers (r 1 : DihedralGroup n)).Normal ∧
      IsCyclic (zpowers (r 1 : DihedralGroup n)) ∧
      sr 0 * r 1 ≠ (r 1 : DihedralGroup n) * sr 0) ∧
    -- witness for (a) and (c): A₃ = ⟨(123)⟩ in S₃
    ((alternatingGroup (Fin 3)).Normal ∧
      alternatingGroup (Fin 3) = zpowers (swap 0 1 * swap 1 2 : Perm (Fin 3)) ∧
      IsCyclic (alternatingGroup (Fin 3)) ∧
      (∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a) ∧
      (swap 0 1 : Perm (Fin 3)) * (swap 0 1 * swap 1 2) = swap 1 2 ∧
      (swap 0 1 * swap 1 2 : Perm (Fin 3)) * swap 0 1 = swap 0 2 ∧
      (swap 1 2 : Perm (Fin 3)) ≠ swap 0 2) ∧
    -- witness for (b): Q₈, with i = a 1, j = xa 0, k = xa 3, -1 = a 2
    ((∀ H : Subgroup Q8, H.Normal) ∧ (a 1 : Q8) * xa 0 = xa 3 ∧ (xa 0 : Q8) * a 1 = xa 1 ∧
      (xa 1 : Q8) = a 2 * xa 3 ∧ (xa 3 : Q8) ≠ xa 1) := by
  have nrm : (alternatingGroup (Fin 3)).Normal := inferInstance
  have c3 : (swap 0 1 * swap 1 2 : Perm (Fin 3)) ∈ alternatingGroup (Fin 3) :=
    Perm.mem_alternatingGroup.2 (by decide)
  have ne : (swap 0 1 : Perm (Fin 3)) * (swap 0 1 * swap 1 2) ≠
      (swap 0 1 * swap 1 2) * swap 0 1 := by decide
  have ab3 : ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a := by
    simp only [Equiv.Perm.mem_alternatingGroup]; decide
  have gen : alternatingGroup (Fin 3) = zpowers (swap 0 1 * swap 1 2 : Perm (Fin 3)) := by
    apply le_antisymm
    · intro x hx
      have key : ∀ x : Perm (Fin 3), Perm.sign x = 1 →
          x = (swap 0 1 * swap 1 2) ^ 0 ∨ x = (swap 0 1 * swap 1 2) ^ 1 ∨
          x = (swap 0 1 * swap 1 2) ^ 2 := by decide
      rcases key x (Perm.mem_alternatingGroup.1 hx) with e | e | e <;> rw [e] <;>
        exact pow_mem (mem_zpowers _) _
    · exact zpowers_le.2 c3
  have cy : IsCyclic (alternatingGroup (Fin 3)) := by rw [gen]; infer_instance
  refine ⟨fun h => ne (h _ _ nrm _ _ c3), fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_,
    ⟨nrm, gen, cy, ab3, by decide, by decide, by decide⟩,
    ⟨q8_normal, by decide, by decide, by decide, by decide⟩⟩
  · have : ¬ ∀ a b : Q8, a * b = b * a := by decide
    exact this (h Q8 q8_normal)
  · have ab : ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a := by
      simp only [Equiv.Perm.mem_alternatingGroup]; decide
    exact ne (h _ _ nrm ab _ c3 (swap 0 1)).symm
  · intro G _ N hN h2 n hn g
    have := hN
    exact two_central h2 hn g
  · intro G _ _ h a b
    exact comm_lt_six h a b
  · rw [Nat.card_eq_fintype_card]; decide
  · intro n hn
    refine ⟨rot_cyclic.2, rot_cyclic.1, fun e => ?_⟩
    rw [sr_mul_r, r_mul_sr] at e
    have e := sr.inj e
    have : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination e
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega

/-- `x.grp.cosets.normal-subgroups.04.solution` -/
theorem ns04 {G : Type*} [Group G] (H : Subgroup G)
    (h : ∀ x : G, MulAut.conj x • H ≤ H) (g : G) :
    MulAut.conj g⁻¹ • H ≤ H ∧ H = MulAut.conj g • (MulAut.conj g⁻¹ • H) ∧
    MulAut.conj g • (MulAut.conj g⁻¹ • H) ≤ MulAut.conj g • H ∧ MulAut.conj g • H = H := by
  have a := h g⁻¹
  have b : H = MulAut.conj g • (MulAut.conj g⁻¹ • H) := by
    rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have c : MulAut.conj g • (MulAut.conj g⁻¹ • H) ≤ MulAut.conj g • H :=
    pointwise_smul_le_pointwise_smul_iff.2 a
  exact ⟨a, b, c, le_antisymm (h g) (b.le.trans c)⟩

/-- `x.grp.cosets.normal-subgroups.05.solution` -/
theorem ns05 :
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ g : G, ∃ k : G, g • (H : Set G) = MulOpposite.op k • (H : Set G)) →
      ∀ g : G, ∃ k : G,
        -- A
        g • (H : Set G) = MulOpposite.op k • (H : Set G) ∧
        -- C
        MulOpposite.op k • (H : Set G) = MulOpposite.op g • (H : Set G) ∧
        -- E
        g • (H : Set G) = MulOpposite.op g • (H : Set G) ∧
        -- B
        MulOpposite.op g⁻¹ • (g • (H : Set G)) = H ∧ k * g⁻¹ ∈ H) ∧
    -- F and D are false, in S₃ with H = A₃
    (∃ (g k : Perm (Fin 3)),
      g • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) =
        MulOpposite.op k • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) ∧ g ≠ k ∧
      g • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) =
        MulOpposite.op g • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) ∧
      ∃ h ∈ alternatingGroup (Fin 3), g * h ≠ h * g) := by
  constructor
  · intro G _ H hyp g
    obtain ⟨k, hk⟩ := hyp g
    have gk : g ∈ MulOpposite.op k • (H : Set G) := by
      rw [← hk]
      exact ⟨1, H.one_mem, by simp⟩
    have gk' : g * k⁻¹ ∈ H := (mem_rightCoset_iff k).1 gk
    have kg : k * g⁻¹ ∈ H := by simpa using H.inv_mem gk'
    have C : MulOpposite.op k • (H : Set G) = MulOpposite.op g • (H : Set G) :=
      (rightCoset_eq_iff H).2 (by simpa using H.inv_mem kg |> fun x => by simpa using x)
    have E := hk.trans C
    refine ⟨k, hk, C, E, ?_, kg⟩
    rw [E, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]
  · have nrm : (alternatingGroup (Fin 3)).Normal := inferInstance
    have key : ∀ x : Perm (Fin 3), x • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) =
        MulOpposite.op x • (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) :=
      fun x => normal_iff_eq_cosets _ |>.1 nrm x
    refine ⟨swap 0 1, swap 1 2, ?_, by decide, key _, swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide), by decide⟩
    rw [key]
    exact (rightCoset_eq_iff _).2 (by rw [Equiv.Perm.mem_alternatingGroup]; decide)

/-- `x.grp.cosets.normal-subgroups.06.solution` -/
theorem ns06 : ∃ V : Subgroup S4,
    (V : Set S4) = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
    V.Normal ∧ (∀ x : S4, x ∈ V ↔ x = 1 ∨ x.cycleType = {2, 2}) ∧
    Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3} = V ∧
    Subgroup.closure ({swap 0 1, finRotate 4} : Set S4) = ⊤ ∧
    swap 0 1 * (swap 0 1 * swap 2 3) * (swap 0 1)⁻¹ = (swap 0 1 * swap 2 3 : S4) ∧
    swap 0 1 * (swap 0 2 * swap 1 3) * (swap 0 1)⁻¹ = (swap 1 2 * swap 0 3 : S4) ∧
    finRotate 4 * (swap 0 1 * swap 2 3) * (finRotate 4)⁻¹ = (swap 1 2 * swap 3 0 : S4) ∧
    finRotate 4 * (swap 0 2 * swap 1 3) * (finRotate 4)⁻¹ = (swap 1 3 * swap 2 0 : S4) := by
  have good := tS4.2 V4 (by simp [LS4])
  have e : V4 = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} := by
    decide +kernel
  refine ⟨ofSet _ good, ?_, ofSet_normal _ _, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide⟩
  · change (V4 : Set S4) = _
    rw [e]; simp
  · intro x
    change x ∈ V4 ↔ _
    revert x
    decide +kernel
  · apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · change _ ∈ V4; decide +kernel
      · change _ ∈ V4; decide +kernel
    · intro x hx
      change x ∈ V4 at hx
      rw [e] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have m1 : (swap 0 1 * swap 2 3 : S4) ∈ Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3} :=
        subset_closure (by simp)
      have m2 : (swap 0 2 * swap 1 3 : S4) ∈ Subgroup.closure {swap 0 1 * swap 2 3, swap 0 2 * swap 1 3} :=
        subset_closure (by simp)
      rcases hx with rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact m1
      · exact m2
      · have : (swap 0 3 * swap 1 2 : S4) = (swap 0 1 * swap 2 3) * (swap 0 2 * swap 1 3) := by
          decide
        rw [this]; exact mul_mem m1 m2
  · have h := Equiv.Perm.closure_cycle_adjacent_swap (σ := finRotate 4)
      (isCycle_finRotate) (supportFinset_finRotate) 0
    have : finRotate 4 0 = 1 := by decide
    rw [this] at h
    rw [Set.pair_comm]; exact h

/-! ### normal-calculus 13 -/

lemma comm_of_factors {G : Type*} [Group G] (N M : Subgroup G) [N.Normal] [M.Normal]
    (nc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (mc : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (nm : ∀ a ∈ N, ∀ b ∈ M, a * b = b * a) (full : N ⊔ M = ⊤) (x y : G) : x * y = y * x := by
  have d : ∀ z : G, ∃ a ∈ N, ∃ b ∈ M, a * b = z := by
    intro z
    have : z ∈ N ⊔ M := full ▸ mem_top z
    exact mem_sup_of_normal_left.1 this
  obtain ⟨a, ha, b, hb, rfl⟩ := d x
  obtain ⟨c, hc, e, he, rfl⟩ := d y
  have h1 : Commute a c := nc a ha c hc
  have h2 : Commute a e := nm a ha e he
  have h3 : Commute b c := (nm c hc b hb).symm
  have h4 : Commute b e := mc b hb e he
  exact ((h1.mul_right h2).mul_left (h3.mul_right h4)).eq

lemma product_small {G : Type*} [Group G] [Finite G] (h : Nat.card G < 8) (N M : Subgroup G)
    [N.Normal] [M.Normal] (nc : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (mc : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) (full : N ⊔ M = ⊤) (x y : G) : x * y = y * x := by
  by_cases h6 : Nat.card G ≠ 6
  · by_cases h7 : Nat.card G = 7
    · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      have := isCyclic_of_prime_card (p := 7) h7
      exact IsCyclic.commGroup.mul_comm x y
    · exact comm_lt_six (by omega) x y
  push Not at h6
  have dv : ∀ K : Subgroup G, Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 3 ∨
      Nat.card K = 6 := by
    intro K
    have d := K.card_subgroup_dvd_card
    rw [h6] at d
    have := Nat.le_of_dvd (by norm_num) d
    have : Nat.card K ≠ 0 := Nat.card_pos.ne'
    have : Nat.card K ≠ 4 := fun e => by rw [e] at d; norm_num at d
    have : Nat.card K ≠ 5 := fun e => by rw [e] at d; norm_num at d
    omega
  have whole : ∀ (K : Subgroup G), (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) → K = ⊤ → x * y = y * x :=
    fun K c t => c x (t ▸ mem_top x) y (t ▸ mem_top y)
  have six : ∀ K : Subgroup G, Nat.card K = 6 → K = ⊤ :=
    fun K e => eq_top_of_card_eq K (e.trans h6.symm)
  have one : ∀ K : Subgroup G, Nat.card K = 1 → K = ⊥ := fun K e => eq_bot_of_card_eq K e
  rcases dv N with n | n | n | n
  · exact whole M mc (by rwa [one N n, bot_sup_eq] at full)
  · exact comm_of_factors N M nc mc (fun a ha b _ => (two_central n ha b).symm) full x y
  · rcases dv M with m | m | m | m
    · exact whole N nc (by rwa [one M m, sup_bot_eq] at full)
    · exact comm_of_factors N M nc mc (fun a _ b hb => two_central m hb a) full x y
    · exfalso
      have c := card_dvd_of_le (le_top : N ⊔ M ≤ ⊤)
      have le : Nat.card (N ⊔ M : Subgroup G) ∣ 9 := by
        have e : (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = N ⊔ M := by
          rw [comap_map_eq, QuotientGroup.ker_mk', sup_comm]
        have i1 : (N ⊔ M).index = (M.map (QuotientGroup.mk' N)).index := by
          rw [← e, index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
        have d := M.card_map_dvd (QuotientGroup.mk' N)
        have a := (M.map (QuotientGroup.mk' N)).card_mul_index
        have b := (N ⊔ M).card_mul_index
        have q : Nat.card (G ⧸ N) = 2 := by
          have := N.card_eq_card_quotient_mul_card_subgroup
          rw [h6, n] at this
          omega
        rw [q] at a
        have dq : Nat.card (M.map (QuotientGroup.mk' N)) ∣ 2 := ⟨_, a.symm⟩
        have d1 : Nat.card (M.map (QuotientGroup.mk' N)) = 1 := by
          have := Nat.dvd_gcd dq (m ▸ d)
          simpa using this
        rw [d1, one_mul] at a
        rw [i1, a, h6] at b
        exact ⟨3, by omega⟩
      rw [full, card_top, h6] at le
      omega
    · exact whole M mc (six M m)
  · exact whole N nc (six N n)

def RD : Finset D4 := {r 0, r 1, r 2, r 3}
def VD : Finset D4 := {r 0, r 2, sr 0, sr 2}

/-- `x.grp.cosets.normal-calculus.13.solution` -/
theorem nc13 :
    (∃ R V : Subgroup D4, (R : Set D4) = ↑RD ∧ (V : Set D4) = ↑VD ∧ R = zpowers (r 1) ∧
      R.Normal ∧ V.Normal ∧ (∀ a ∈ R, ∀ b ∈ R, a * b = b * a) ∧
      (∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧ R ⊔ V = ⊤ ∧ Nat.card D4 = 8 ∧
      ¬ ∀ a b : D4, a * b = b * a) ∧
    (∃ I J : Subgroup Q8, I = zpowers (a 1) ∧ J = zpowers (xa 0) ∧ I.Normal ∧ J.Normal ∧
      IsCyclic I ∧ IsCyclic J ∧ ((I ⊓ J : Subgroup Q8) : Set Q8) = {a 0, a 2} ∧
      I ⊔ J = ⊤ ∧ Nat.card I = 4 ∧ Nat.card J = 4 ∧ Nat.card Q8 = 8 ∧
      ¬ ∀ x y : Q8, x * y = y * x) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ N M : Subgroup G, N.Normal →
      M.Normal → (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) → (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) →
      N ⊔ M = ⊤ → ∀ x y : G, x * y = y * x) ∧
    (∀ N : Subgroup (Perm (Fin 3)), N.Normal → (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) →
      N = ⊥ ∨ N = alternatingGroup (Fin 3)) ∧
    (∀ (G : Type*) [Group G] (N M : Subgroup G), N.Normal → M.Normal →
      (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) → (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) →
      N ⊔ M = ⊤ → N ⊓ M = ⊥ → ∀ x y : G, x * y = y * x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have gr := tD4.2 RD (by decide)
    have gv := tD4.2 VD (by decide)
    have mr : ∀ x : D4, x ∈ ofSet _ gr ↔ x ∈ RD := fun _ => Iff.rfl
    have mv : ∀ x : D4, x ∈ ofSet _ gv ↔ x ∈ VD := fun _ => Iff.rfl
    refine ⟨ofSet _ gr, ofSet _ gv, rfl, rfl, ?_, ofSet_normal _ _, ofSet_normal _ _, ?_, ?_, ?_,
      by rw [DihedralGroup.nat_card], by decide⟩
    · apply le_antisymm
      · intro x hx
        rw [mr] at hx
        have : ∀ x ∈ RD, x = (r 1 : D4) ^ 0 ∨ x = r 1 ^ 1 ∨ x = r 1 ^ 2 ∨ x = r 1 ^ 3 := by decide
        rcases this x hx with rfl | rfl | rfl | rfl <;> exact pow_mem (mem_zpowers _) _
      · rw [zpowers_le, mr]; decide
    · have : ∀ a ∈ RD, ∀ b ∈ RD, a * b = b * a := by decide
      exact this
    · have : ∀ a ∈ VD, ∀ b ∈ VD, a * b = b * a := by decide
      exact this
    · rw [eq_top_iff]
      intro x _
      have : ∀ x : D4, ∃ u ∈ RD, ∃ v ∈ VD, u * v = x := by decide
      obtain ⟨u, hu, v, hv, rfl⟩ := this x
      exact mul_mem (Subgroup.mem_sup_left ((mr u).2 hu)) (Subgroup.mem_sup_right ((mv v).2 hv))
  · have m4 : ∀ (g x : Q8), g ^ 4 = 1 → (x ∈ zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 ∨ x = g ^ 3) := by
      intro g x g4
      constructor
      · intro hx
        obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hx
        have z : g ^ (4 : ℤ) = 1 := by rw [zpow_ofNat, g4]
        have : g ^ j = g ^ (j % 4) := by
          conv_lhs => rw [← Int.mul_ediv_add_emod j 4]
          rw [zpow_add, zpow_mul, z, one_zpow, one_mul]
        rw [this]
        have : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> simp [zpow_ofNat]
      · rintro (rfl | rfl | rfl | rfl)
        exacts [one_mem _, mem_zpowers _, pow_mem (mem_zpowers _) _, pow_mem (mem_zpowers _) _]
    have i4 : (a 1 : Q8) ^ 4 = 1 := by decide
    have j4 : (xa 0 : Q8) ^ 4 = 1 := by decide
    have o : ∀ g : Q8, g ^ 4 = 1 → g ^ 2 ≠ 1 → orderOf g = 4 := fun g h4 h2 =>
      orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    refine ⟨_, _, rfl, rfl, q8_normal _, q8_normal _, inferInstance, inferInstance, ?_, ?_,
      by rw [Nat.card_zpowers, o _ i4 (by decide)], by rw [Nat.card_zpowers, o _ j4 (by decide)],
      by rw [Nat.card_eq_fintype_card]; rfl, by decide⟩
    · ext x
      rw [coe_inf, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, m4 _ _ i4, m4 _ _ j4]
      revert x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · rw [eq_top_iff]
      intro x _
      have : ∀ x : Q8, ∃ m n : Fin 4, (a 1) ^ (m : ℕ) * (xa 0) ^ (n : ℕ) = x := by decide
      obtain ⟨m, n, rfl⟩ := this x
      exact mul_mem (Subgroup.mem_sup_left (pow_mem (mem_zpowers _) _))
        (Subgroup.mem_sup_right (pow_mem (mem_zpowers _) _))
  · intro G _ _ h N M _ _ nc mc full x y
    exact product_small h N M nc mc full x y
  · intro N hN ab
    have d : Nat.card N ∣ 6 := by
      have := N.card_subgroup_dvd_card
      rwa [card_s3] at this
    have le := Nat.le_of_dvd (by norm_num) d
    have pos : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have : Nat.card N = 1 ∨ Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 6 := by
      have : Nat.card N ≠ 4 := fun e => by rw [e] at d; norm_num at d
      have : Nat.card N ≠ 5 := fun e => by rw [e] at d; norm_num at d
      omega
    rcases this with h | h | h | h
    · exact .inl (eq_bot_of_card_eq N h)
    · exfalso
      obtain ⟨y, y1, -⟩ := (Nat.card_eq_two_iff' (1 : N)).1 h
      have central : ∀ g : Perm (Fin 3), g * y.1 = y.1 * g := two_central h y.2
      have : ∀ z : Perm (Fin 3), (∀ g, g * z = z * g) → z = 1 := by decide
      exact y1 (Subtype.ext (this _ central))
    · right
      have i2 : N.index = 2 := by
        have := N.card_mul_index
        rw [h, card_s3] at this
        omega
      exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two i2
    · exfalso
      have t : N = ⊤ := eq_top_of_card_eq N (h.trans card_s3.symm)
      have : ¬ ∀ a b : Perm (Fin 3), a * b = b * a := by decide
      exact this fun a b => ab a (t ▸ mem_top a) b (t ▸ mem_top b)
  · intro G _ N M _ _ nc mc full dis x y
    refine comm_of_factors N M nc mc (fun a ha b hb => ?_) full x y
    exact commute_of_normal_of_disjoint N M inferInstance inferInstance
      (disjoint_iff.2 dis) a b ha hb

/-! ### normal-calculus 14 -/

lemma chain {G : Type*} [Group G] (V A : Subgroup G) (hV : V ≠ ⊥) (hA : A ≠ ⊤) (le : V ≤ A)
    (cover : ∀ N : Subgroup G, N.Normal ↔ N = ⊥ ∨ N = V ∨ N = A ∨ N = ⊤) :
    (∀ N : Subgroup G, IsMinNormal N ↔ N = V) ∧ (∀ N : Subgroup G, IsMaxNormal N ↔ N = A) := by
  have nV : V.Normal := (cover V).2 (.inr (.inl rfl))
  have nA : A.Normal := (cover A).2 (.inr (.inr (.inl rfl)))
  have VT : V ≠ ⊤ := fun h => hA (top_le_iff.1 (h ▸ le))
  have Ab : A ≠ ⊥ := fun h => hV (le_bot_iff.1 (h ▸ le))
  constructor
  · intro N
    constructor
    · rintro ⟨n, ne, m⟩
      have VN : V ≤ N → N = V := fun h =>
        ((m V nV h).resolve_left hV).symm
      rcases (cover N).1 n with h | h | h | h
      · exact absurd h ne
      · exact h
      · exact VN (h ▸ le)
      · exact VN (h ▸ le_top)
    · rintro rfl
      refine ⟨nV, hV, fun K k hK => ?_⟩
      rcases (cover K).1 k with h | h | h | h
      · exact .inl h
      · exact .inr h
      · exact .inr (le_antisymm hK (h ▸ le))
      · exact (VT (top_le_iff.1 (h ▸ hK))).elim
  · intro N
    constructor
    · rintro ⟨n, ne, m⟩
      have NA : N ≤ A → N = A := fun h => ((m A nA h).resolve_right hA).symm
      rcases (cover N).1 n with h | h | h | h
      · exact NA (h ▸ bot_le)
      · exact NA (h ▸ le)
      · exact h
      · exact absurd h ne
    · rintro rfl
      refine ⟨nA, hA, fun K k hK => ?_⟩
      rcases (cover K).1 k with h | h | h | h
      · exact (Ab (le_bot_iff.1 (h ▸ hK))).elim
      · exact .inl (le_antisymm (h ▸ le) hK)
      · exact .inl h
      · exact .inr h

lemma chain_fin {G : Type*} [Group G] [Fintype G] [DecidableEq G] (V A : Finset G)
    (t : Table ({{1}, V, A, Finset.univ} : Finset (Finset G)))
    (good : ∀ S ∈ ({{1}, V, A, Finset.univ} : Finset (Finset G)), NormalSet S)
    (hV : ∃ x ∈ V, x ≠ 1) (hA : ∃ x, x ∉ A) (le : V ⊆ A) :
    (∀ N : Subgroup G, IsMinNormal N ↔ (N : Set G) = ↑V) ∧
    (∀ N : Subgroup G, IsMaxNormal N ↔ (N : Set G) = ↑A) := by
  have gV := good V (by simp)
  have gA := good A (by simp)
  have eqv : ∀ (N : Subgroup G) (S : Finset G) (g : NormalSet S),
      (N : Set G) = ↑S ↔ N = ofSet S g := fun N S g =>
    SetLike.coe_set_eq (p := N) (q := ofSet S g)
  have c := chain (ofSet V gV) (ofSet A gA) ?_ ?_ ?_ ?_
  · exact ⟨fun N => (c.1 N).trans (eqv N V gV).symm, fun N => (c.2 N).trans (eqv N A gA).symm⟩
  · intro h
    obtain ⟨x, hx, x1⟩ := hV
    have : x ∈ ofSet V gV := hx
    rw [h, mem_bot] at this
    exact x1 this
  · intro h
    obtain ⟨x, hx⟩ := hA
    have : x ∈ ofSet A gA := h ▸ mem_top x
    exact hx this
  · exact fun x hx => le hx
  · intro N
    rw [t N]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    have b : (N : Set G) = ↑({1} : Finset G) ↔ N = ⊥ := by
      constructor
      · intro h; apply SetLike.coe_injective; rw [h]; simp
      · rintro rfl; simp
    have u : (N : Set G) = ↑(Finset.univ : Finset G) ↔ N = ⊤ := by
      constructor
      · intro h; apply SetLike.coe_injective; rw [h]; simp
      · rintro rfl; simp
    rw [b, u, eqv N V gV, eqv N A gA]

lemma exist_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : Finset (Finset G)}
    (good : ∀ S ∈ L, NormalSet S) (M : Finset (Finset G)) (h : M ⊆ L) :
    ∀ S ∈ M, ∃ N : Subgroup G, (N : Set G) = ↑S :=
  fun S hS => ⟨ofSet S (good S (h hS)), rfl⟩

set_option maxHeartbeats 1000000 in
/-- `x.grp.cosets.normal-calculus.14.solution` -/
theorem nc14 :
    ((∀ N : Subgroup D4, IsMinNormal N ↔ ∃ S ∈ ({{r 0, r 2}} : Finset (Finset D4)),
        (N : Set D4) = ↑S) ∧
      (∀ N : Subgroup D4, IsMaxNormal N ↔ ∃ S ∈ ({{r 0, r 1, r 2, r 3}, {r 0, r 2, sr 0, sr 2},
        {r 0, r 2, sr 1, sr 3}} : Finset (Finset D4)), (N : Set D4) = ↑S)) ∧
    ((∀ N : Subgroup Q8, IsMinNormal N ↔ ∃ S ∈ ({{a 0, a 2}} : Finset (Finset Q8)),
        (N : Set Q8) = ↑S) ∧
      (∀ N : Subgroup Q8, IsMaxNormal N ↔ ∃ S ∈ ({{a 0, a 1, a 2, a 3}, {a 0, a 2, xa 0, xa 2},
        {a 0, a 2, xa 1, xa 3}} : Finset (Finset Q8)), (N : Set Q8) = ↑S)) ∧
    ((∀ N : Subgroup A4, IsMinNormal N ↔ ∃ S ∈ ({VA} : Finset (Finset A4)), (N : Set A4) = ↑S) ∧
      (∀ N : Subgroup A4, IsMaxNormal N ↔ ∃ S ∈ ({VA} : Finset (Finset A4)), (N : Set A4) = ↑S)) ∧
    ((∀ N : Subgroup S4, IsMinNormal N ↔ ∃ S ∈ ({V4} : Finset (Finset S4)), (N : Set S4) = ↑S) ∧
      (∀ N : Subgroup S4, IsMaxNormal N ↔ ∃ S ∈ ({A4s} : Finset (Finset S4)), (N : Set S4) = ↑S)) ∧
    ((∀ N : Subgroup D6, IsMinNormal N ↔ ∃ S ∈ ({{r 0, r 3}, {r 0, r 2, r 4}} :
        Finset (Finset D6)), (N : Set D6) = ↑S) ∧
      (∀ N : Subgroup D6, IsMaxNormal N ↔ ∃ S ∈ ({{r 0, r 1, r 2, r 3, r 4, r 5},
        {r 0, r 2, r 4, sr 0, sr 2, sr 4}, {r 0, r 2, r 4, sr 1, sr 3, sr 5}} :
        Finset (Finset D6)), (N : Set D6) = ↑S)) ∧
    V4.card = 4 ∧ VA.card = 4 ∧ A4s.card = 12 ∧
    -- every listed set is a subgroup
    ((∀ S ∈ ({{r 0, r 2}} : Finset (Finset D4)), ∃ N : Subgroup D4, (N : Set D4) = ↑S) ∧
     (∀ S ∈ ({{r 0, r 1, r 2, r 3}, {r 0, r 2, sr 0, sr 2}, {r 0, r 2, sr 1, sr 3}} :
        Finset (Finset D4)), ∃ N : Subgroup D4, (N : Set D4) = ↑S) ∧
     (∀ S ∈ ({{a 0, a 2}} : Finset (Finset Q8)), ∃ N : Subgroup Q8, (N : Set Q8) = ↑S) ∧
     (∀ S ∈ ({{a 0, a 1, a 2, a 3}, {a 0, a 2, xa 0, xa 2}, {a 0, a 2, xa 1, xa 3}} :
        Finset (Finset Q8)), ∃ N : Subgroup Q8, (N : Set Q8) = ↑S) ∧
     (∀ S ∈ ({VA} : Finset (Finset A4)), ∃ N : Subgroup A4, (N : Set A4) = ↑S) ∧
     (∀ S ∈ ({V4} : Finset (Finset S4)), ∃ N : Subgroup S4, (N : Set S4) = ↑S) ∧
     (∀ S ∈ ({A4s} : Finset (Finset S4)), ∃ N : Subgroup S4, (N : Set S4) = ↑S) ∧
     (∀ S ∈ ({{r 0, r 3}, {r 0, r 2, r 4}} : Finset (Finset D6)),
        ∃ N : Subgroup D6, (N : Set D6) = ↑S) ∧
     (∀ S ∈ ({{r 0, r 1, r 2, r 3, r 4, r 5}, {r 0, r 2, r 4, sr 0, sr 2, sr 4},
        {r 0, r 2, r 4, sr 1, sr 3, sr 5}} : Finset (Finset D6)),
        ∃ N : Subgroup D6, (N : Set D6) = ↑S)) :=
  ⟨minmax tD4.1 tD4.2 _ _ (by decide +kernel) (by decide +kernel),
   minmax tQ8.1 tQ8.2 _ _ (by decide +kernel) (by decide +kernel),
   by
     have h := chain_fin (G := A4) VA VA tA4.1 tA4.2 (by decide +kernel)
       ⟨al (swap 0 1 * swap 1 2), by decide +kernel⟩ (Finset.Subset.refl _)
     simpa only [Finset.mem_singleton, exists_eq_left] using h,
   by
     have le : V4 ⊆ A4s := fun x hx => by
       simp only [V4, A4s, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
       exact hx.2
     have h := chain_fin (G := S4) V4 A4s tS4.1 tS4.2
       ⟨swap 0 1 * swap 2 3, by decide +kernel, by decide⟩
       ⟨swap 0 1, by decide +kernel⟩ le
     simpa only [Finset.mem_singleton, exists_eq_left] using h,
   minmax tD6.1 tD6.2 _ _ (by decide +kernel) (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel,
   exist_of tD4.2 _ (by decide +kernel), exist_of tD4.2 _ (by decide +kernel),
   exist_of tQ8.2 _ (by decide +kernel), exist_of tQ8.2 _ (by decide +kernel),
   exist_of tA4.2 _ (by decide +kernel), exist_of tS4.2 _ (by decide +kernel),
   exist_of tS4.2 _ (by decide +kernel), exist_of tD6.2 _ (by decide +kernel),
   exist_of tD6.2 _ (by decide +kernel)⟩

/-! ### normal-calculus 15, 16, 17 -/

/-- `x.grp.cosets.normal-calculus.15.solution` -/
theorem nc15 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), H ≠ ⊤ → ∀ g : G,
      (H : Set G) * ((MulAut.conj g • H : Subgroup G) : Set G) ≠ Set.univ) ∧
    (let H : Finset S4 := Finset.univ.filter (fun p => p 3 = 3)
     let H' : Finset S4 := H.image (fun p => swap 0 3 * p * (swap 0 3)⁻¹)
     H' = Finset.univ.filter (fun p => p 0 = 0) ∧ H' ≠ H ∧ H.card = 6 ∧ H'.card = 6 ∧
     H ∩ H' = {1, swap 1 2} ∧ (Finset.image₂ (· * ·) H H').card = 18 ∧
     Finset.image₂ (· * ·) H H' ≠ Finset.univ ∧ 2 * 18 > Fintype.card S4) := by
  constructor
  · intro G _ H ne g full
    apply ne
    have inv : ((MulAut.conj g • H : Subgroup G) : Set G) * (H : Set G) = Set.univ := by
      have := congrArg (·⁻¹) full
      simpa only [mul_inv_rev, inv_coe_set, Set.inv_univ] using this
    have gm : g ∈ ((MulAut.conj g • H : Subgroup G) : Set G) * (H : Set G) := by
      rw [inv]; trivial
    obtain ⟨x, hx, h, hh, e⟩ := Set.mem_mul.1 gm
    have H'eq : (MulAut.conj g • H : Subgroup G) = MulAut.conj x • H := by
      rw [← e, map_mul, mul_smul, conj_smul_eq_self_of_mem hh]
    have eq : H = MulAut.conj g • H := by
      have a : MulAut.conj x⁻¹ • (MulAut.conj g • H) = H := by
        rw [H'eq, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      have b : MulAut.conj x⁻¹ • (MulAut.conj g • H) = MulAut.conj g • H :=
        conj_smul_eq_self_of_mem (inv_mem (SetLike.mem_coe.1 hx))
      exact a.symm.trans b
    rw [← eq, coe_mul_coe] at full
    exact SetLike.coe_injective (full.trans coe_top.symm)
  · decide +kernel

lemma ham {A : Type*} [CommGroup A] (h : ∀ a : A, IsOfFinOrder a ∧ ¬ 4 ∣ orderOf a) :
    ∀ H : Subgroup (Q8 × A), H.Normal := by
  intro H
  refine ⟨?_⟩
  rintro ⟨q, y⟩ hx ⟨p, z⟩
  have c : (p, z) * (q, y) * (p, z)⁻¹ = (p * q * p⁻¹, y) := by
    ext <;> simp [mul_comm z y]
  rw [c]
  have key : ∀ p q : Q8, p * q * p⁻¹ = q ∨ (p * q * p⁻¹ = q ^ 3 ∧ q ^ 4 = 1) := by decide
  rcases key p q with e | ⟨e, q4⟩
  · rw [e]; exact hx
  rw [e]
  obtain ⟨k, k4, ky⟩ : ∃ k : ℕ, k % 4 = 3 ∧ y ^ k = y := by
    have nd := (h y).2
    have yd := pow_orderOf_eq_one y
    have pos := (h y).1.orderOf_pos
    have mk : ∀ t : ℕ, y ^ (1 + orderOf y * t) = y := fun t => by
      rw [pow_add, pow_mul, yd, one_pow, mul_one, pow_one]
    rcases Nat.even_or_odd (orderOf y) with ev | od
    · refine ⟨1 + orderOf y * 1, ?_, mk 1⟩
      have := Nat.even_iff.1 ev
      omega
    · refine ⟨1 + orderOf y * (2 * orderOf y), ?_, mk _⟩
      obtain ⟨m, hm⟩ := od
      have : 1 + orderOf y * (2 * orderOf y) = 4 * (2 * m * m + 2 * m) + 3 := by rw [hm]; ring
      omega
  have : (q ^ 3, y) = (q, y) ^ k := by
    ext
    · change q ^ 3 = q ^ k
      rw [← Nat.div_add_mod k 4, pow_add, pow_mul, q4, one_pow, one_mul, k4]
    · change y = y ^ k
      rw [ky]
  rw [this]; exact pow_mem hx k

lemma q8_prod_noncomm (A : Type*) [Group A] : ¬ ∀ u v : Q8 × A, u * v = v * u := by
  intro h
  have := congrArg Prod.fst (h (a 1, 1) (xa 0, 1))
  have ne : (a 1 : Q8) * xa 0 ≠ xa 0 * a 1 := by decide
  exact ne this

/-- `x.grp.cosets.normal-calculus.16.solution` -/
theorem nc16 :
    (∀ (A : Type*) [CommGroup A], (∀ a : A, IsOfFinOrder a ∧ ¬ 4 ∣ orderOf a) →
      (∀ H : Subgroup (Q8 × A), H.Normal) ∧ ¬ ∀ u v : Q8 × A, u * v = v * u) ∧
    (∀ (E B : Type*) [CommGroup E] [CommGroup B], (∀ x : E, x ^ 2 = 1) →
      (∀ b : B, IsOfFinOrder b ∧ Odd (orderOf b)) →
      ∀ u : E × B, IsOfFinOrder u ∧ ¬ 4 ∣ orderOf u) := by
  refine ⟨fun A _ h => ⟨ham h, q8_prod_noncomm A⟩, ?_⟩
  intro E B _ _ he hb u
  have od := (hb u.2).2
  have p : u ^ (2 * orderOf u.2) = 1 := by
    ext
    · change u.1 ^ (2 * orderOf u.2) = 1
      rw [pow_mul, he, one_pow]
    · change u.2 ^ (2 * orderOf u.2) = 1
      rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have pos : 0 < 2 * orderOf u.2 := by
    have := (hb u.2).1.orderOf_pos; omega
  refine ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨_, pos, p⟩, fun d => ?_⟩
  have := d.trans (orderOf_dvd_of_pow_eq_one p)
  have := Nat.odd_iff.1 od
  omega

lemma not_normal_cyc {C : Type*} [CommGroup C] (c : C) (c4 : orderOf c = 4) :
    ¬ (zpowers ((a 1 : Q8), c)).Normal := by
  intro h
  have m := h.conj_mem _ (mem_zpowers _) (xa 0, 1)
  have e : ((xa 0 : Q8), (1 : C)) * (a 1, c) * (xa 0, 1)⁻¹ = (a 3, c) := by
    ext
    · change (xa 0 : Q8) * a 1 * (xa 0)⁻¹ = a 3
      decide
    · simp
  rw [e] at m
  obtain ⟨t, ht⟩ := mem_zpowers_iff.1 m
  have h1 : (a 1 : Q8) ^ t = a 3 := congrArg Prod.fst ht
  have h2 : c ^ t = c := congrArg Prod.snd ht
  have h3 : (a 3 : Q8) = (a 1) ^ (3 : ℤ) := by rw [zpow_ofNat]; decide
  have o : orderOf (a 1 : Q8) = 4 := by
    rw [QuaternionGroup.orderOf_a_one]
  rw [h3, zpow_eq_zpow_iff_modEq, o] at h1
  have h2' : c ^ t = c ^ (1 : ℤ) := by rwa [zpow_one]
  rw [zpow_eq_zpow_iff_modEq, c4] at h2'
  unfold Int.ModEq at h1 h2'
  omega

/-- `x.grp.cosets.normal-calculus.17.solution` -/
theorem nc17 :
    (¬ (zpowers ((a 1 : Q8), Multiplicative.ofAdd (1 : ZMod 4))).Normal) ∧
    Nat.card (zpowers ((a 1 : Q8), Multiplicative.ofAdd (1 : ZMod 4))) = 4 ∧
    (∀ n : ℕ, 1 ≤ n →
      (((¬ ∀ u v : Q8 × Multiplicative (ZMod n), u * v = v * u) ∧
        ∀ H : Subgroup (Q8 × Multiplicative (ZMod n)), H.Normal) ↔ ¬ 4 ∣ n)) := by
  have o4 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  refine ⟨not_normal_cyc _ o4, ?_, fun n hn => ?_⟩
  · rw [Nat.card_zpowers, Prod.orderOf, o4, QuaternionGroup.orderOf_a_one]; rfl
  have : NeZero n := ⟨by omega⟩
  constructor
  · rintro ⟨-, all⟩ d
    let c : Multiplicative (ZMod n) := Multiplicative.ofAdd ((n / 4 : ℕ) : ZMod n)
    have c4 : orderOf c = 4 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by omega),
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd d), Nat.div_div_self d (by omega)]
    exact not_normal_cyc c c4 (all _)
  · intro nd
    refine ⟨q8_prod_noncomm _, ham fun x => ⟨isOfFinOrder_of_finite x, fun d => nd ?_⟩⟩
    have := d.trans (orderOf_dvd_card (x := x))
    simpa using this

/-! ### normal-calculus 18 to 21 -/

/-- `x.grp.cosets.normal-calculus.20.solution` -/
theorem nc20 (n : ℕ) (hn : 3 ≤ n) : IsT (DihedralGroup n) ↔ ¬ 4 ∣ n := by
  have : 0 < n := by omega
  exact ⟨fun t d => notT_D4 (isT_of_surjective (red d) (red_surj d) t), isT_dihedral⟩

lemma q8_T : IsT Q8 := fun _ _ _ _ => q8_normal _

lemma cyc_D (n : ℕ) (hn : n % 2 = 1) (N : Subgroup (DihedralGroup n)) (nN : N.Normal)
    (ne : N ≠ ⊤) : IsCyclic N := by
  have := (rot_cyclic (n := n)).1
  by_cases hs : ∀ i, sr i ∉ N
  · exact isCyclic_of_le (le_rot hs)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  exfalso
  apply ne
  have h2 := r2_of_sr hi
  have all : ∀ c : ZMod n, r c ∈ N := by
    intro c
    have e : (2 : ZMod n) * ((n + 1) / 2 : ℕ) = 1 := by
      have e : 2 * ((n + 1) / 2) = n + 1 := by omega
      have := congrArg (fun t : ℕ => (t : ZMod n)) e
      simpa using this
    have := r_mem h2 (((n + 1) / 2 : ℕ) * c)
    rwa [← mul_assoc, e, one_mul] at this
  rw [eq_top_iff]
  rintro (c | c) -
  · exact all c
  · have : sr c = sr i * r (c - i) := by rw [sr_mul_r]; congr 1; ring
    rw [this]; exact mul_mem hi (all _)

lemma cyc_Q3 (N : Subgroup (QuaternionGroup 3)) (nN : N.Normal) (ne : N ≠ ⊤) : IsCyclic N := by
  by_cases hs : ∀ i, xa i ∉ N
  · have : N ≤ zpowers (a 1) := by
      intro x hx
      rcases x with i | i
      · have : ∀ i : ZMod (2 * 3), ∃ m : Fin 6, (a 1 : QuaternionGroup 3) ^ (m : ℕ) = a i := by
          decide
        obtain ⟨m, hm⟩ := this i
        rw [← hm]; exact pow_mem (mem_zpowers _) _
      · exact absurd hx (hs i)
    exact isCyclic_of_le this
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  exfalso
  apply ne
  have c := nN.conj_mem _ hi (a 1)
  have p := mul_mem hi c
  have sq := mul_mem hi hi
  have key : ∀ i : ZMod (2 * 3), ∀ g : QuaternionGroup 3, ∃ m k : Fin 6, ∃ e : Fin 2,
      (xa i * (a 1 * xa i * (a 1)⁻¹)) ^ (m : ℕ) * (xa i * xa i) ^ (k : ℕ) * (xa i) ^ (e : ℕ) = g := by
    decide +kernel
  rw [eq_top_iff]
  intro g _
  obtain ⟨m, k, e, h⟩ := key i g
  rw [← h]
  exact mul_mem (mul_mem (pow_mem p _) (pow_mem sq _)) (pow_mem hi _)

lemma s3_iso : Nonempty (Perm (Fin 3) ≃* DihedralGroup 3) := by
  have h := (Arche.Lessons.Catalogue.Sylow.OrderTwicePrime.certificate (q := 3) Nat.prime_three
    (by norm_num)).1 (Perm (Fin 3)) (by rw [card_s3])
  rcases h.1 with ⟨⟨e⟩⟩ | h
  · exfalso
    have : ¬ ∀ a b : Perm (Fin 3), a * b = b * a := by decide
    exact this fun a b => e.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)
  · exact h

lemma cyc_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : ∀ N : Subgroup H, N.Normal → N ≠ ⊤ → IsCyclic N) :
    ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → IsCyclic N := by
  intro N nN ne
  have m := nN.map e.toMonoidHom e.surjective
  have ne' : N.map e.toMonoidHom ≠ ⊤ := by
    intro t
    apply ne
    have := congrArg (comap e.toMonoidHom) t
    rwa [comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective, comap_top] at this
  have := h _ m ne'
  exact (e.subgroupMap N).isCyclic.2 this

lemma t_small (G : Type*) [Group G] [Finite G] (le : Nat.card G ≤ 12)
    (nd : IsEmpty (G ≃* D4)) (na : IsEmpty (G ≃* A4)) : IsT G := by
  by_cases cm : ∀ x y : G, x * y = y * x
  · exact isT_of_comm cm
  have pos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → False := by
    intro p pp e
    have := Fact.mk pp
    have := isCyclic_of_prime_card e
    exact cm fun x y => IsCyclic.commGroup.mul_comm x y
  have sq : ∀ p : ℕ, p.Prime → Nat.card G = p ^ 2 → False := by
    intro p pp e
    have := Fact.mk pp
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (G := G) e
    exact cm fun x y => this.is_comm.comm x y
  have tw : ∀ q : ℕ, q.Prime → q ≠ 2 → q % 4 ≠ 0 → Nat.card G = 2 * q → IsT G := by
    intro q pq q2 q4 e
    have h := (Arche.Lessons.Catalogue.Sylow.OrderTwicePrime.certificate (q := q) pq q2).1 G e
    rcases h.1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact isT_of_comm fun a b => f.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)
    · exact (isT_congr f).2 (isT_dihedral (by omega))
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 ∨
      Nat.card G = 6 ∨ Nat.card G = 7 ∨ Nat.card G = 8 ∨ Nat.card G = 9 ∨ Nat.card G = 10 ∨
      Nat.card G = 11 ∨ Nat.card G = 12 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e
  · have := (Nat.card_eq_one_iff_unique.1 e).1
    exact isT_of_comm fun _ _ => Subsingleton.elim _ _
  · exact (cyc 2 Nat.prime_two e).elim
  · exact (cyc 3 Nat.prime_three e).elim
  · exact (sq 2 Nat.prime_two e).elim
  · exact (cyc 5 Nat.prime_five e).elim
  · exact tw 3 Nat.prime_three (by norm_num) (by norm_num) e
  · exact (cyc 7 (by norm_num) e).elim
  · have h := Arche.Lessons.Astra.ClassificationOrder1.Branch.certificate e cm
    obtain ⟨⟨x, hx⟩, h⟩ := h
    rcases (h x hx).2.2.2.2.2 with ⟨⟨f⟩, -⟩ | ⟨⟨f⟩, -⟩
    · exact (nd.false f).elim
    · exact (isT_congr f).2 q8_T
  · exact (sq 3 Nat.prime_three e).elim
  · exact tw 5 Nat.prime_five (by norm_num) (by norm_num) e
  · exact (cyc 11 (by norm_num) e).elim
  · obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
    have h := (Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table.classification e P).2.2
    rcases h with ⟨-, -, -, -, ⟨f⟩⟩ | ⟨-, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
    · exact (na.false f).elim
    · rcases h with ⟨c, -⟩ | ⟨-, ⟨f⟩⟩
      · exact (cm fun x y => c.is_comm.comm x y).elim
      · exact (isT_congr f).2 (isT_of_cyclic_proper cyc_Q3)
    · rcases h with ⟨c, -⟩ | ⟨-, ⟨f⟩⟩
      · exact (cm fun x y => c.is_comm.comm x y).elim
      · exact (isT_congr f).2 (isT_dihedral (by norm_num))

lemma prime_sq_cyc (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (h : Nat.card G = p * p)
    (N : Subgroup G) (ne : N ≠ ⊤) : IsCyclic N := by
  have pp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact (Nat.mul_pos pp.pos pp.pos).ne')
  have d := N.card_subgroup_dvd_card
  rw [h, ← sq, Nat.dvd_prime_pow pp] at d
  obtain ⟨k, hk, e⟩ := d
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · have : N = ⊥ := eq_bot_of_card_eq N (by simpa using e)
    subst this; infer_instance
  · exact isCyclic_of_prime_card (p := p) (by simpa using e)
  · exact (ne (eq_top_of_card_eq N (by rw [e, h, sq]))).elim

abbrev C (n : ℕ) := Multiplicative (ZMod n)

lemma cyc_Q8 (N : Subgroup Q8) (_ : N.Normal) (ne : N ≠ ⊤) : IsCyclic N := by
  have : ∀ S ∈ LQ8, S ≠ Finset.univ → ∃ g ∈ S, ∀ x ∈ S, ∃ m : Fin 4, g ^ (m : ℕ) = x := by
    decide +kernel
  obtain ⟨S, hS, e⟩ := (tQ8.1 N).1 (q8_normal N)
  have neS : S ≠ Finset.univ := by
    rintro rfl
    apply ne
    apply SetLike.coe_injective
    rw [e]; simp
  obtain ⟨g, hg, h⟩ := this S hS neS
  have gm : g ∈ N := by rw [← SetLike.mem_coe, e]; exact hg
  have le : N ≤ zpowers g := by
    intro x hx
    rw [← SetLike.mem_coe, e] at hx
    obtain ⟨m, rfl⟩ := h x hx
    exact pow_mem (mem_zpowers _) _
  exact isCyclic_of_le le

/-- A T-group of order at most 12 with a proper normal non-cyclic subgroup is one of four. -/
lemma missed (G : Type*) [Group G] [Finite G] (le : Nat.card G ≤ 12) (t : IsT G)
    (ex : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N) :
    Nonempty (G ≃* D6) ∨ Nonempty (G ≃* C 2 × C 4) ∨ Nonempty (G ≃* C 2 × C 2 × C 2) ∨
      Nonempty (G ≃* C 2 × C 6) := by
  obtain ⟨N, nN, ne, nc⟩ := ex
  have notc : IsCyclic G → False := fun _ => nc inferInstance
  have small : (∀ (H : Type) [Group H], Nonempty (G ≃* H) →
      (∀ M : Subgroup H, M.Normal → M ≠ ⊤ → IsCyclic M) → False) := by
    intro H _ ⟨e⟩ h
    exact nc (cyc_congr e h N nN ne)
  have pos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → False := by
    intro p pp e
    have := Fact.mk pp
    exact notc (isCyclic_of_prime_card e)
  have sq : ∀ p : ℕ, p.Prime → Nat.card G = p * p → False := by
    intro p pp e
    have := Fact.mk pp
    exact nc (prime_sq_cyc p e N ne)
  have tw : ∀ q : ℕ, q.Prime → q ≠ 2 → (q = 3 ∨ q = 5) → Nat.card G = 2 * q → False := by
    intro q pq q2 q35 e
    have h := (Arche.Lessons.Catalogue.Sylow.OrderTwicePrime.certificate (q := q) pq q2).1 G e
    rcases h.1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact notc (isCyclic_of_surjective f.symm f.symm.surjective)
    · rcases q35 with rfl | rfl
      · exact small _ ⟨f⟩ (cyc_D 3 (by norm_num))
      · exact small _ ⟨f⟩ (cyc_D 5 (by norm_num))
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 ∨
      Nat.card G = 6 ∨ Nat.card G = 7 ∨ Nat.card G = 8 ∨ Nat.card G = 9 ∨ Nat.card G = 10 ∨
      Nat.card G = 11 ∨ Nat.card G = 12 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e | e | e
  · have := (Nat.card_eq_one_iff_unique.1 e).1
    exact (notc inferInstance).elim
  · exact (cyc 2 Nat.prime_two e).elim
  · exact (cyc 3 Nat.prime_three e).elim
  · exact (sq 2 Nat.prime_two e).elim
  · exact (cyc 5 Nat.prime_five e).elim
  · exact (tw 3 Nat.prime_three (by norm_num) (.inl rfl) e).elim
  · exact (cyc 7 (by norm_num) e).elim
  · by_cases cm : ∀ x y : G, x * y = y * x
    · let inst : CommGroup G := { ‹Group G› with mul_comm := cm }
      rcases Arche.Lessons.Astra.ClassificationOrder1.Structure.abelian e with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact (notc (isCyclic_of_surjective f.symm f.symm.surjective)).elim
      · exact .inr (.inl ⟨f.trans MulEquiv.prodComm⟩)
      · exact .inr (.inr (.inl ⟨f⟩))
    · have h := Arche.Lessons.Astra.ClassificationOrder1.Branch.certificate e cm
      obtain ⟨⟨x, hx⟩, h⟩ := h
      rcases (h x hx).2.2.2.2.2 with ⟨⟨f⟩, -⟩ | ⟨⟨f⟩, -⟩
      · exact (notT_D4 ((isT_congr f).1 t)).elim
      · exact (small _ ⟨f⟩ cyc_Q8).elim
  · exact (sq 3 Nat.prime_three e).elim
  · exact (tw 5 Nat.prime_five (by norm_num) (.inr rfl) e).elim
  · exact (cyc 11 (by norm_num) e).elim
  · obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
    have h := (Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table.classification e P).2.2
    rcases h with ⟨-, -, -, -, ⟨f⟩⟩ | ⟨-, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
    · exact (notT_A4 ((isT_congr f).1 t)).elim
    · rcases h with ⟨-, ⟨f⟩⟩ | ⟨-, ⟨f⟩⟩
      · exact (notc (isCyclic_of_surjective f.symm f.symm.surjective)).elim
      · exact (small _ ⟨f⟩ cyc_Q3).elim
    · rcases h with ⟨-, ⟨f⟩⟩ | ⟨-, ⟨f⟩⟩
      · exact .inr (.inr (.inr ⟨f.trans MulEquiv.prodComm⟩))
      · exact .inl ⟨f⟩

/-- `x.grp.cosets.normal-calculus.18.solution` -/
theorem nc18 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 12 →
      (IsT G ↔ IsEmpty (G ≃* D4) ∧ IsEmpty (G ≃* A4))) ∧
    (¬ IsT D4 ∧ ¬ IsT A4) ∧
    (∀ (G : Type*) [Group G], (∀ N : Subgroup G, N.Normal → N ≠ ⊤ → IsCyclic N) → IsT G) ∧
    ((∀ N : Subgroup (Perm (Fin 3)), N.Normal → N ≠ ⊤ → IsCyclic N) ∧
     (∀ N : Subgroup (DihedralGroup 5), N.Normal → N ≠ ⊤ → IsCyclic N) ∧
     (∀ N : Subgroup Q8, N.Normal → N ≠ ⊤ → IsCyclic N) ∧
     (∀ N : Subgroup (QuaternionGroup 3), N.Normal → N ≠ ⊤ → IsCyclic N) ∧
     (∀ (G : Type) [Group G] [IsCyclic G], ∀ N : Subgroup G, IsCyclic N) ∧
     (∀ N : Subgroup (C 2 × C 2), N ≠ ⊤ → IsCyclic N) ∧
     (∀ N : Subgroup (C 3 × C 3), N ≠ ⊤ → IsCyclic N)) ∧
    ((IsT D6 ∧ ∃ N : Subgroup D6, N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N) ∧
     (IsT (C 2 × C 4) ∧ ∃ N : Subgroup (C 2 × C 4), N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N) ∧
     (IsT (C 2 × C 2 × C 2) ∧
        ∃ N : Subgroup (C 2 × C 2 × C 2), N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N) ∧
     (IsT (C 2 × C 6) ∧ ∃ N : Subgroup (C 2 × C 6), N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N)) ∧
    (∀ n : ℕ, 3 ∣ n → ¬ IsT (Perm (Fin 3) × C n)) ∧
    -- (b): there are no other missed T-groups
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 12 → IsT G →
      (∃ N : Subgroup G, N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N) →
      Nonempty (G ≃* D6) ∨ Nonempty (G ≃* C 2 × C 4) ∨ Nonempty (G ≃* C 2 × C 2 × C 2) ∨
        Nonempty (G ≃* C 2 × C 6)) := by
  have prod : ∀ (m k : ℕ) (x y z : C m × C k), x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → y ≠ 1 → x ≠ y →
      z ∉ Subgroup.closure {x, y} →
      ∃ N : Subgroup (C m × C k), N.Normal ∧ N ≠ ⊤ ∧ ¬ IsCyclic N := by
    intro m k x y z x2 y2 x1 y1 xy hz
    refine ⟨Subgroup.closure {x, y}, inferInstance, fun t => hz (t ▸ mem_top z), ?_⟩
    exact not_cyclic (subset_closure (by simp)) (subset_closure (by simp)) x2 y2 x1 y1 xy
  have inker : ∀ {G H : Type} [Group G] [Group H] (f : G →* H) (x y z : G), f x = 1 → f y = 1 →
      f z ≠ 1 → z ∉ Subgroup.closure {x, y} := by
    intro G H _ _ f x y z hx hy hz h
    have : Subgroup.closure {x, y} ≤ f.ker := by
      rw [closure_le]; rintro w (rfl | rfl) <;> assumption
    exact hz (this h)
  refine ⟨?_, ⟨notT_D4, notT_A4⟩, fun G _ h => isT_of_cyclic_proper h, ⟨?_, ?_, ?_, cyc_Q3, ?_,
    ?_, ?_⟩, ⟨⟨isT_dihedral (by norm_num), ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩, ?_, fun G _ _ le t ex => missed G le t ex⟩
  · intro G _ _ le
    refine ⟨fun t => ⟨⟨fun e => notT_D4 ((isT_congr e).1 t)⟩,
      ⟨fun e => notT_A4 ((isT_congr e).1 t)⟩⟩, fun h => t_small G le h.1 h.2⟩
  · obtain ⟨e⟩ := s3_iso
    exact cyc_congr e (cyc_D 3 (by norm_num))
  · exact cyc_D 5 (by norm_num)
  · exact cyc_Q8
  · intro G _ _ N; infer_instance
  · exact fun N ne => prime_sq_cyc 2 (by simp [C]) N ne
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact fun N ne => prime_sq_cyc 3 (by simp [C]) N ne
  · have g := tD6.2 {r 0, r 2, r 4, sr 0, sr 2, sr 4} (by decide)
    refine ⟨ofSet _ g, ofSet_normal _ _, fun t => ?_, ?_⟩
    · have : r 1 ∈ ofSet _ g := t ▸ mem_top _
      have no : (r 1 : D6) ∉ ({r 0, r 2, r 4, sr 0, sr 2, sr 4} : Finset D6) := by decide
      exact no this
    · have m0 : (sr 0 : D6) ∈ ofSet _ g := by
        change _ ∈ ({r 0, r 2, r 4, sr 0, sr 2, sr 4} : Finset D6); decide
      have m2 : (sr 2 : D6) ∈ ofSet _ g := by
        change _ ∈ ({r 0, r 2, r 4, sr 0, sr 2, sr 4} : Finset D6); decide
      exact not_cyclic m0 m2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact isT_of_comm fun a b => mul_comm a b
  · refine prod 2 4 (Multiplicative.ofAdd 1, 1) (1, Multiplicative.ofAdd 2)
      (1, Multiplicative.ofAdd 1) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    exact inker ((powMonoidHom 2).comp (MonoidHom.snd (C 2) (C 4))) _ _ _ (by decide) (by decide)
      (by decide)
  · exact isT_of_comm fun a b => mul_comm a b
  · refine ⟨Subgroup.closure {(Multiplicative.ofAdd 1, 1, 1), (1, Multiplicative.ofAdd 1, 1)},
      inferInstance, fun t => ?_, not_cyclic (G := C 2 × C 2 × C 2)
      (a := (Multiplicative.ofAdd 1, 1, 1)) (b := (1, Multiplicative.ofAdd 1, 1))
      (subset_closure (by simp))
      (subset_closure (by simp)) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    exact inker ((MonoidHom.snd (C 2) (C 2)).comp (MonoidHom.snd (C 2) (C 2 × C 2)))
      (Multiplicative.ofAdd 1, 1, 1) (1, Multiplicative.ofAdd 1, 1)
      (1, 1, Multiplicative.ofAdd 1) rfl rfl (by decide) (t ▸ mem_top _)
  · exact isT_of_comm fun a b => mul_comm a b
  · refine prod 2 6 (Multiplicative.ofAdd 1, 1) (1, Multiplicative.ofAdd 3)
      (1, Multiplicative.ofAdd 1) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    exact inker ((powMonoidHom 2).comp (MonoidHom.snd (C 2) (C 6))) _ _ _ (by decide) (by decide)
      (by decide)
  · intro n d t
    have f3 : IsT (Perm (Fin 3) × C 3) := by
      let f : C n →* C 3 := AddMonoidHom.toMultiplicative (ZMod.castHom d (ZMod 3)).toAddMonoidHom
      have hf : Function.Surjective f := ZMod.castHom_surjective d
      refine isT_of_surjective ((MonoidHom.id (Perm (Fin 3))).prodMap f) ?_ t
      rintro ⟨p, c⟩
      obtain ⟨c', rfl⟩ := hf c
      exact ⟨(p, c'), rfl⟩
    let N : Subgroup (Perm (Fin 3) × C 3) := (alternatingGroup (Fin 3)).prod ⊤
    have : N.Normal := prod_normal _ _
    let k : Perm (Fin 3) × C 3 := (swap 0 1 * swap 1 2, Multiplicative.ofAdd 1)
    refine not_isT (N := N) ?_ (k := k) (g := (swap 0 1, 1)) ?_ ?_ f3
    · rintro ⟨x, c⟩ ⟨hx, -⟩ ⟨y, e⟩ ⟨hy, -⟩
      have ab : ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a := by
        simp only [Equiv.Perm.mem_alternatingGroup]; decide
      exact Prod.ext (ab x hx y hy) (mul_comm c e)
    · exact ⟨Perm.mem_alternatingGroup.2 (by decide), mem_top _⟩
    · intro h
      have k3 : k ^ 3 = 1 := by decide
      obtain ⟨j, hj⟩ := mem_zpowers_iff.1 h
      have z : k ^ (3 : ℤ) = 1 := by rw [zpow_ofNat, k3]
      have : k ^ j = k ^ (j % 3) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod j 3]
        rw [zpow_add, zpow_mul, z, one_zpow, one_mul]
      rw [this] at hj
      have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases this with e | e | e <;> rw [e] at hj <;> revert hj <;>
        simp only [zpow_zero, zpow_one, zpow_ofNat] <;> decide

lemma nc19_p1 {G : Type*} [Group G] (N M : Subgroup G) (h : IsMinNormal N) (hM : M.Normal) :
    (N ⊓ M).Normal ∧ (N ≤ M ∨ N ⊓ M = ⊥) := by
  obtain ⟨n, _, m⟩ := h
  have i : (N ⊓ M).Normal := by
    have := n
    infer_instance
  refine ⟨i, ?_⟩
  rcases m _ i inf_le_left with h | h
  · exact .inr h
  · exact .inl (inf_eq_left.1 h)

lemma nc19_p2 {G : Type*} [Group G] (N N' : Subgroup G) (h : IsMinNormal N) (h' : IsMinNormal N')
    (ne : N ≠ N') : N ⊓ N' = ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N', x * y = y * x := by
  have d : N ⊓ N' = ⊥ := by
    rcases (nc19_p1 N N' h h'.1).2 with le | e
    · rcases h'.2.2 N h.1 le with e | e
      · exact absurd e h.2.1
      · exact absurd e ne
    · exact e
  exact ⟨d, fun x hx y hy => commute_of_normal_of_disjoint N N' h.1 h'.1 (disjoint_iff.2 d)
    x y hx hy⟩

/-- `x.grp.cosets.normal-calculus.19.solution` -/
theorem nc19 :
    (∀ (G : Type*) [Group G] (N M : Subgroup G), IsMinNormal N → M.Normal →
      (N ⊓ M).Normal ∧ (N ≤ M ∨ N ⊓ M = ⊥)) ∧
    (∀ (G : Type*) [Group G] (N N' : Subgroup G), IsMinNormal N → IsMinNormal N' → N ≠ N' →
      N ⊓ N' = ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N', x * y = y * x) ∧
    (∃ N N' : Subgroup D6, (N : Set D6) = {r 0, r 3} ∧ (N' : Set D6) = {r 0, r 2, r 4} ∧
      IsMinNormal N ∧ IsMinNormal N' ∧ N ⊓ N' = ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N', x * y = y * x) := by
  refine ⟨fun G _ N M h hM => nc19_p1 N M h hM, fun G _ N N' h h' ne => nc19_p2 N N' h h' ne, ?_⟩
  have g := tD6.2 {r 0, r 3} (by decide)
  have g' := tD6.2 {r 0, r 2, r 4} (by decide)
  have m := nc14.2.2.2.2.1.1
  have h := (m (ofSet _ g)).2 ⟨_, by simp, rfl⟩
  have h' := (m (ofSet _ g')).2 ⟨_, by simp, rfl⟩
  have ne : ofSet _ g ≠ ofSet _ g' := by
    intro e
    have : (r 3 : D6) ∈ ofSet _ g' := e ▸ (show r 3 ∈ ({r 0, r 3} : Finset D6) by decide)
    have no : (r 3 : D6) ∉ ({r 0, r 2, r 4} : Finset D6) := by decide
    exact no this
  exact ⟨_, _, by simp [ofSet], by simp [ofSet], h, h', nc19_p2 _ _ h h' ne⟩

/-- `x.grp.cosets.normal-calculus.21.solution` -/
theorem nc21 :
    (¬ ∀ (G : Type) [Group G] (N K : Subgroup G), N.Normal → K ≤ N →
      (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) → K.Normal) ∧
    (∀ (G : Type*) [Group G] (N K : Subgroup G), N.Normal → K ≤ N → IsCyclic N → K.Normal) ∧
    (¬ ∀ (G : Type) [Group G] (N K : Subgroup G), N.Normal → K ≤ N →
      (∀ H : Subgroup N, H.Normal) → K.Normal) ∧
    (∀ (G : Type*) [Group G] (N K : Subgroup G), N.Normal → K ≤ N → IsCyclic N →
      ∀ H ≤ K, H.Normal) ∧
    -- the counterexample to (a) and (c)
    (∃ N K : Subgroup S4,
      (N : Set S4) = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
      K = zpowers (swap 0 1 * swap 2 3) ∧ N.Normal ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
      (∀ H : Subgroup N, H.Normal) ∧ K ≤ N ∧ ¬ K.Normal) := by
  have good := tS4.2 V4 (by simp [LS4])
  have nV := ofSet_normal _ good
  have ab : ∀ a ∈ ofSet _ good, ∀ b ∈ ofSet _ good, a * b = b * a := by
    have : ∀ x ∈ V4, ∀ y ∈ V4, x * y = y * x := by decide +kernel
    exact this
  let k : S4 := swap 0 1 * swap 2 3
  have le : zpowers k ≤ ofSet _ good := by
    rw [zpowers_le]; change k ∈ V4; decide +kernel
  have nn : ¬ (zpowers k).Normal := by
    intro h
    rcases mem_zp2 (show k ^ 2 = 1 by decide) (h.conj_mem k (mem_zpowers k) (swap 1 2))
      with e | e <;> revert e <;> decide
  have all : ∀ H : Subgroup (ofSet _ good), H.Normal := by
    intro H
    refine ⟨fun x hx g => ?_⟩
    have : g * x * g⁻¹ = x := by
      apply Subtype.ext
      change (g : S4) * x * (g : S4)⁻¹ = x
      rw [ab _ g.2 _ x.2, mul_inv_cancel_right]
    rwa [this]
  have e : (ofSet _ good : Set S4) =
      {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} := by
    have e : V4 = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} := by
      decide +kernel
    change (V4 : Set S4) = _
    rw [e]; simp
  exact ⟨fun h => nn (h S4 _ _ nV le ab), fun G _ N K _ le _ => normal_of_le_cyclic le,
    fun h => nn (h S4 _ _ nV le all),
    fun G _ N K _ le _ H hH => normal_of_le_cyclic (hH.trans le),
    ⟨_, _, e, rfl, nV, ab, all, le, nn⟩⟩

end Arche.Lessons.Sol.L1.B43
