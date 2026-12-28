import Mathlib
import Arche.Lessons.GroupSeries.NormalClosureSeries
import Arche.Lessons.CertFour.PermSmall.NormalS4
import Arche.Lessons.Permutations.SymmetricNormal

/-!
Certificates for ten worked solutions on subnormal series (batch L7 B15):
`x.grp.series.subnormal-series.05` to `.14`.
-/

namespace Arche.Lessons.Sol.L7.B15

open Arche.Lessons.GroupSeries.NormalClosureSeries
open Arche.Lessons.CertFour.PermSmall Arche.Lessons.CertFour.PermSmall.Shared
open Equiv Equiv.Perm Subgroup
open scoped Pointwise

instance : DecidablePred (· ∈ A 4) := fun _ => decidable_of_iff _ mem_alternatingGroup.symm

/-! ### Chains and defects -/

section Chains
variable {G : Type*} [Group G] {H N : Subgroup G}

lemma chain_top : HasChain (⊤ : Subgroup G) ⊤ 0 :=
  ⟨fun _ => ⊤, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

lemma chain_zero : HasChain H ⊤ 0 ↔ H = ⊤ := by
  constructor
  · rintro ⟨C, h0, hd, -⟩; exact hd.symm.trans h0
  · rintro rfl; exact chain_top

lemma chain_step {e : ℕ} (h : HasChain N ⊤ e) (le : H ≤ N) (hn : (H.subgroupOf N).Normal) :
    HasChain H ⊤ (e + 1) := by
  obtain ⟨C, h0, hd, hC⟩ := h
  refine ⟨fun i => if i ≤ e then C i else H, by simpa using h0, by simp, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  · beta_reduce
    rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
    exact hC i h
  · beta_reduce
    rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self _), hd]
    exact ⟨le, hn⟩

lemma chain_normal (h : H.Normal) : HasChain H ⊤ 1 :=
  chain_step chain_top le_top inferInstance

lemma normal_of_chain_one (h : HasChain H ⊤ 1) : H.Normal := by
  obtain ⟨C, h0, hd, hC⟩ := h
  have := (hC 0 Nat.one_pos).2
  rw [hd, h0] at this
  exact ⟨fun x hx g => this.conj_mem ⟨x, mem_top x⟩ (mem_subgroupOf.2 hx) ⟨g, mem_top g⟩⟩

lemma subnormal_of_chain {d : ℕ} (h : HasChain H ⊤ d) : H.IsSubnormal :=
  isSubnormal_iff_chain.2 ⟨d, h⟩

lemma defect_top : IsDefect (⊤ : Subgroup G) 0 := ⟨chain_top, fun _ _ => Nat.zero_le _⟩

lemma defect_one (hn : H.Normal) (ne : H ≠ ⊤) : IsDefect H 1 :=
  ⟨chain_normal hn, fun e he => Nat.one_le_iff_ne_zero.2 fun h0 => ne (chain_zero.1 (h0 ▸ he))⟩

lemma defect_two (h : HasChain H ⊤ 2) (ne : H ≠ ⊤) (nn : ¬H.Normal) : IsDefect H 2 := by
  refine ⟨h, fun e he => ?_⟩
  match e, he with
  | 0, he => exact absurd (chain_zero.1 he) ne
  | 1, he => exact absurd (normal_of_chain_one he) nn
  | e + 2, _ => omega

lemma defect_exists (h : H.IsSubnormal) : ∃ d, IsDefect H d := by
  classical
  have hx := isSubnormal_iff_chain.1 h
  exact ⟨Nat.find hx, Nat.find_spec hx, fun _ he => Nat.find_min' hx he⟩

lemma defect_iff_closure {d : ℕ} : IsDefect H d ↔ IsLeast {e | closureTerm H ⊤ e = H} d := by
  simp only [IsDefect, hasChain_iff]

lemma chain_map {G' : Type*} [Group G'] (f : G →* G') (hf : Function.Surjective f) {d : ℕ}
    (h : HasChain H ⊤ d) : HasChain (H.map f) ⊤ d := by
  obtain ⟨C, h0, hd, hC⟩ := h
  refine ⟨fun i => (C i).map f, by simp [h0, map_top_of_surjective f hf], by simp [hd],
    fun i hi => ⟨map_mono (hC i hi).1, ?_⟩⟩
  have n := (normal_subgroupOf_iff_le_normalizer (hC i hi).1).1 (hC i hi).2
  exact (normal_subgroupOf_iff_le_normalizer (map_mono (hC i hi).1)).2
    ((map_mono n).trans (le_normalizer_map f))

lemma chain_comap {G' : Type*} [Group G'] (f : G' →* G) {d : ℕ}
    (h : HasChain H ⊤ d) : HasChain (H.comap f) ⊤ d := by
  obtain ⟨C, h0, hd, hC⟩ := h
  refine ⟨fun i => (C i).comap f, by simp [h0], by simp [hd],
    fun i hi => ⟨comap_mono (hC i hi).1, ?_⟩⟩
  have n := (normal_subgroupOf_iff_le_normalizer (hC i hi).1).1 (hC i hi).2
  exact (normal_subgroupOf_iff_le_normalizer (comap_mono (hC i hi).1)).2
    ((comap_mono n).trans (le_normalizer_comap f))

lemma defect_equiv {G' : Type*} [Group G'] (e : G ≃* G') {d : ℕ} (h : IsDefect H d) :
    IsDefect (H.map e.toMonoidHom) d := by
  refine ⟨chain_map _ e.surjective h.1, fun k hk => h.2 ?_⟩
  have := chain_map e.symm.toMonoidHom e.symm.surjective hk
  have eq : (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
    rw [map_map]
    have : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
      ext x; simp
    rw [this, map_id]
  rwa [eq] at this

/-- A subgroup `N ≠ H` above `H` equal to the normal closure of `H` in it blocks subnormality. -/
lemma not_subnormal (H N : Subgroup G) (le : H ≤ N) (ne : H ≠ N) (st : closureIn H N = N) :
    ¬H.IsSubnormal := by
  intro h
  obtain ⟨d, hd⟩ := isSubnormal_iff_chain.1 h
  have all : ∀ j, closureTerm H N j = N := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => exact (congrArg (closureIn H) ih).trans st
  have := mono (H := H) (le_top : N ≤ ⊤) d
  rw [all, hasChain_iff.1 hd] at this
  exact ne (le_antisymm le this)

end Chains

/-! ### `S₄` and `A₄` -/

abbrev C1 : Subgroup (Perm (Fin 4)) := zpowers d1
abbrev C2 : Subgroup (Perm (Fin 4)) := zpowers d2
abbrev C3 : Subgroup (Perm (Fin 4)) := zpowers d3

lemma mem_zp {G : Type*} [Group G] {a x : G} (h : a * a = 1) :
    x ∈ zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; simp only; rw [hm, ← two_mul, zpow_mul, h2, one_zpow]
    · right; simp only; rw [hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    exacts [one_mem _, mem_zpowers _]

lemma m1 {x : Perm (Fin 4)} : x ∈ C1 ↔ x = 1 ∨ x = d1 := mem_zp (by decide)
lemma m2 {x : Perm (Fin 4)} : x ∈ C2 ↔ x = 1 ∨ x = d2 := mem_zp (by decide)
lemma m3 {x : Perm (Fin 4)} : x ∈ C3 ↔ x = 1 ∨ x = d3 := mem_zp (by decide)

instance : DecidablePred (· ∈ C1) := fun _ => decidable_of_iff _ m1.symm
instance : DecidablePred (· ∈ C2) := fun _ => decidable_of_iff _ m2.symm
instance : DecidablePred (· ∈ C3) := fun _ => decidable_of_iff _ m3.symm

lemma C1_le : C1 ≤ V := zpowers_le.2 (mem_V.2 (by simp))
lemma C2_le : C2 ≤ V := zpowers_le.2 (mem_V.2 (by simp))
lemma C3_le : C3 ≤ V := zpowers_le.2 (mem_V.2 (by simp))

lemma V_comm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := by
  intro a ha b hb
  rcases mem_V.1 ha with rfl | rfl | rfl | rfl <;>
    rcases mem_V.1 hb with rfl | rfl | rfl | rfl <;> decide

lemma normal_in_V {H : Subgroup (Perm (Fin 4))} (h : H ≤ V) : (H.subgroupOf V).Normal :=
  ⟨fun x hx g => by
    rw [mem_subgroupOf] at hx ⊢
    have e : ((g * x * g⁻¹ : V) : Perm (Fin 4)) = x := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      rw [V_comm g g.2 x x.2, mul_inv_cancel_right]
    rw [e]; exact hx⟩

lemma below_V {H : Subgroup (Perm (Fin 4))} (h : H ≤ V) :
    H = ⊥ ∨ H = C1 ∨ H = C2 ∨ H = C3 ∨ H = V := by
  have p12 : d1 * d2 = d3 := by decide
  have p13 : d1 * d3 = d2 := by decide
  have p23 : d2 * d3 = d1 := by decide
  have full : d1 ∈ H → d2 ∈ H → d3 ∈ H → H = V := fun a b c => le_antisymm h fun x hx => by
    rcases mem_V.1 hx with rfl | rfl | rfl | rfl
    exacts [one_mem _, a, b, c]
  have cls : ∀ x ∈ H, x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3 := fun x hx => mem_V.1 (h hx)
  by_cases a : d1 ∈ H
  · by_cases b : d2 ∈ H
    · exact .inr <| .inr <| .inr <| .inr <| full a b (p12 ▸ mul_mem a b)
    by_cases c : d3 ∈ H
    · exact absurd (p13 ▸ mul_mem a c) b
    refine .inr <| .inl <| le_antisymm (fun x hx => m1.2 ?_) (zpowers_le.2 a)
    rcases cls x hx with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr rfl, absurd hx b, absurd hx c]
  · by_cases b : d2 ∈ H
    · by_cases c : d3 ∈ H
      · exact absurd (p23 ▸ mul_mem b c) a
      refine .inr <| .inr <| .inl <| le_antisymm (fun x hx => m2.2 ?_) (zpowers_le.2 b)
      rcases cls x hx with rfl | rfl | rfl | rfl
      exacts [.inl rfl, absurd hx a, .inr rfl, absurd hx c]
    by_cases c : d3 ∈ H
    · refine .inr <| .inr <| .inr <| .inl <| le_antisymm (fun x hx => m3.2 ?_) (zpowers_le.2 c)
      rcases cls x hx with rfl | rfl | rfl | rfl
      exacts [.inl rfl, absurd hx a, absurd hx b, .inr rfl]
    refine .inl <| (eq_bot_iff_forall _).2 fun x hx => ?_
    rcases cls x hx with rfl | rfl | rfl | rfl
    exacts [rfl, absurd hx a, absurd hx b, absurd hx c]

lemma S4N (N : Subgroup (Perm (Fin 4))) : N.Normal ↔ N = ⊥ ∨ N = V ∨ N = A 4 ∨ N = ⊤ :=
  NormalS4.byClassSizes.1 N
lemma A4N (N : Subgroup (A 4)) : N.Normal ↔ N = ⊥ ∨ N = VA ∨ N = ⊤ :=
  NormalS4.byClassSizes.2.1 N

def listS : List (Subgroup (Perm (Fin 4))) := [⊤, A 4, V, ⊥, C1, C2, C3]

lemma S4_sub_mem {H : Subgroup (Perm (Fin 4))} (h : H.IsSubnormal) : H ∈ listS := by
  have low : ∀ H : Subgroup (Perm (Fin 4)), H ≤ V → H ∈ listS := fun H h => by
    rcases below_V h with rfl | rfl | rfl | rfl | rfl <;> simp [listS]
  induction h with
  | top => simp [listS]
  | step H K le _ hn ih =>
    simp only [listS, List.mem_cons, List.not_mem_nil, or_false] at ih
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : H.Normal :=
        ⟨fun x hx g => hn.conj_mem ⟨x, mem_top x⟩ (mem_subgroupOf.2 hx) ⟨g, mem_top g⟩⟩
      rcases (S4N H).1 this with rfl | rfl | rfl | rfl <;> simp [listS]
    · have e := map_subgroupOf_eq_of_le le
      rcases (A4N _).1 hn with q | q | q <;> rw [q] at e <;> rw [← e]
      · simp [listS]
      · rw [show VA.map (A 4).subtype = V from map_subgroupOf_eq_of_le V_le]; simp [listS]
      · rw [← MonoidHom.range_eq_map, range_subtype]; simp [listS]
    · exact low _ le
    · exact low _ (le.trans bot_le)
    · exact low _ (le.trans C1_le)
    · exact low _ (le.trans C2_le)
    · exact low _ (le.trans C3_le)

lemma A_ne_top : A 4 ≠ ⊤ := fun h => by
  have : swap (0 : Fin 4) 1 ∈ A 4 := h ▸ mem_top _
  rw [mem_alternatingGroup] at this; revert this; decide
lemma V_ne_top : V ≠ ⊤ := fun h => by
  have : swap (0 : Fin 4) 1 ∈ V := h ▸ mem_top _
  revert this; decide
lemma bot_ne_top4 : (⊥ : Subgroup (Perm (Fin 4))) ≠ ⊤ := fun h => by
  have : swap (0 : Fin 4) 1 ∈ (⊥ : Subgroup (Perm (Fin 4))) := h ▸ mem_top _
  rw [mem_bot] at this; revert this; decide

lemma V_normal : V.Normal := (S4N V).2 (by simp)
lemma A_normal : (A 4).Normal := (S4N _).2 (by simp)

lemma C_defect (C : Subgroup (Perm (Fin 4))) (le : C ≤ V) (d : Perm (Fin 4)) (hd : d ∈ C)
    (g : Perm (Fin 4)) (out : g * d * g⁻¹ ∉ C) (ne : C ≠ ⊤) : IsDefect C 2 :=
  defect_two (chain_step (chain_normal V_normal) le (normal_in_V le)) ne
    fun n => out (n.conj_mem d hd g)

lemma C_ne_top {C : Subgroup (Perm (Fin 4))} (le : C ≤ V) : C ≠ ⊤ := fun h =>
  V_ne_top (top_le_iff.1 (h ▸ le))

lemma C1d : IsDefect C1 2 := C_defect C1 C1_le d1 (mem_zpowers _) (swap 1 2)
  (by rw [m1]; decide) (C_ne_top C1_le)
lemma C2d : IsDefect C2 2 := C_defect C2 C2_le d2 (mem_zpowers _) (swap 0 1)
  (by rw [m2]; decide) (C_ne_top C2_le)
lemma C3d : IsDefect C3 2 := C_defect C3 C3_le d3 (mem_zpowers _) (swap 0 1)
  (by rw [m3]; decide) (C_ne_top C3_le)

lemma listS_nodup : listS.Nodup := by
  classical
  let f : Subgroup (Perm (Fin 4)) → Finset (Perm (Fin 4)) :=
    fun H => Finset.univ.filter (fun x => x ∈ H)
  have e : ∀ (H : Subgroup (Perm (Fin 4))) (F : Finset (Perm (Fin 4))),
      (∀ x, x ∈ F ↔ x ∈ H) → f H = F := fun H F h => by
    ext x; simp [f, h]
  apply List.Nodup.of_map f
  have q : listS.map f = [Finset.univ, Finset.univ.filter (· ∈ A 4), Finset.univ.filter (· ∈ V),
      {1}, Finset.univ.filter (· ∈ C1), Finset.univ.filter (· ∈ C2),
      Finset.univ.filter (· ∈ C3)] := by
    simp only [listS, List.map_cons, List.map_nil]
    rw [e ⊤ Finset.univ (by simp), e (A 4) (Finset.univ.filter (· ∈ A 4)) (by simp),
      e V (Finset.univ.filter (· ∈ V)) (by simp), e ⊥ {1} (by simp),
      e C1 (Finset.univ.filter (· ∈ C1)) (by simp), e C2 (Finset.univ.filter (· ∈ C2)) (by simp),
      e C3 (Finset.univ.filter (· ∈ C3)) (by simp)]
  rw [q]
  exact of_decide_eq_true (by rfl)

/-- A subgroup of `A₄` below `V`. -/
lemma A4_below {H : Subgroup (A 4)} (h : H ≤ VA) :
    H = ⊥ ∨ H = C1.subgroupOf (A 4) ∨ H = C2.subgroupOf (A 4) ∨ H = C3.subgroupOf (A 4) ∨
      H = VA := by
  have le : H.map (A 4).subtype ≤ V := by
    rintro _ ⟨x, hx, rfl⟩; exact mem_VA.1 (h hx)
  have e : (H.map (A 4).subtype).subgroupOf (A 4) = H :=
    comap_map_eq_self_of_injective (A 4).subtype_injective H
  rcases below_V le with q | q | q | q | q <;> rw [q] at e
  · exact .inl (by rw [← e, bot_subgroupOf])
  · exact .inr (.inl e.symm)
  · exact .inr (.inr (.inl e.symm))
  · exact .inr (.inr (.inr (.inl e.symm)))
  · exact .inr (.inr (.inr (.inr e.symm)))

def listA : List (Subgroup (A 4)) :=
  [⊤, VA, ⊥, C1.subgroupOf (A 4), C2.subgroupOf (A 4), C3.subgroupOf (A 4)]

lemma A4_sub_mem {H : Subgroup (A 4)} (h : H.IsSubnormal) : H ∈ listA := by
  have low : ∀ H : Subgroup (A 4), H ≤ VA → H ∈ listA := fun H h => by
    rcases A4_below h with rfl | rfl | rfl | rfl | rfl <;> simp [listA]
  induction h with
  | top => simp [listA]
  | step H K le _ hn ih =>
    have cle : ∀ C : Subgroup (Perm (Fin 4)), C ≤ V → C.subgroupOf (A 4) ≤ VA :=
      fun C h x hx => h hx
    simp only [listA, List.mem_cons, List.not_mem_nil, or_false] at ih
    rcases ih with rfl | rfl | rfl | rfl | rfl | rfl
    · have : H.Normal :=
        ⟨fun x hx g => hn.conj_mem ⟨x, mem_top x⟩ (mem_subgroupOf.2 hx) ⟨g, mem_top g⟩⟩
      rcases (A4N H).1 this with rfl | rfl | rfl <;> simp [listA]
    · exact low _ le
    · exact low _ (le.trans bot_le)
    · exact low _ (le.trans (cle _ C1_le))
    · exact low _ (le.trans (cle _ C2_le))
    · exact low _ (le.trans (cle _ C3_le))

lemma listA_nodup : listA.Nodup := by
  have h := listS_nodup
  have inj : ∀ H ∈ [A 4, V, ⊥, C1, C2, C3], (H.subgroupOf (A 4)).map (A 4).subtype = H := by
    intro H hH
    apply map_subgroupOf_eq_of_le
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [le_rfl, V_le, bot_le, C1_le.trans V_le, C2_le.trans V_le, C3_le.trans V_le]
  have e : listA = [A 4, V, ⊥, C1, C2, C3].map (fun H => H.subgroupOf (A 4)) := by
    simp [listA, subgroupOf_self, bot_subgroupOf]
  rw [e]
  refine List.Nodup.map_on (fun x hx y hy q => ?_) (List.nodup_cons.1 h).2
  rw [← inj x hx, ← inj y hy, q]

lemma A4C (C : Subgroup (Perm (Fin 4))) (le : C ≤ V) (d g : Perm (Fin 4)) (hd : d ∈ C)
    (dA : d ∈ A 4) (gA : g ∈ A 4) (out : g * d * g⁻¹ ∉ C) :
    IsDefect (C.subgroupOf (A 4)) 2 := by
  have le' : C.subgroupOf (A 4) ≤ VA := fun x hx => le hx
  have hV : VA.Normal := (A4N _).2 (by simp)
  refine defect_two (chain_step (chain_normal hV) le' ⟨fun x hx g => ?_⟩) (fun h => ?_)
    (fun n => out ?_)
  · rw [mem_subgroupOf] at hx ⊢
    have e : ((g * x * g⁻¹ : VA) : A 4) = x := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      rw [V_comm _ (mem_VA.1 g.2) _ (mem_VA.1 x.2), mul_inv_cancel_right]
    rw [e]; exact hx
  · have : (⟨g, gA⟩ : A 4) * ⟨d, dA⟩ * (⟨g, gA⟩ : A 4)⁻¹ ∈ C.subgroupOf (A 4) := h ▸ mem_top _
    exact out this
  · exact n.conj_mem ⟨d, dA⟩ hd ⟨g, gA⟩

/-! ### Dihedral groups -/

open DihedralGroup

/-- `⟨r^d, s r^c⟩`: rotations `r^i` with `d ∣ i`, reflections `s r^j` with `d ∣ j - c`. -/
def K {n : ℕ} (d c : ZMod n) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with
    | .r i => d ∣ i
    | .sr j => d ∣ j - c}
  one_mem' := by rw [DihedralGroup.one_def]; exact dvd_zero d
  mul_mem' := by
    rintro (i | i) (j | j) a b <;> simp only [Set.mem_ofPred_eq, r_mul_r, r_mul_sr, sr_mul_r,
      sr_mul_sr] at a b ⊢
    · exact dvd_add a b
    · rw [show j - i - c = (j - c) - i by ring]; exact dvd_sub b a
    · rw [show i + j - c = (i - c) + j by ring]; exact dvd_add a b
    · rw [show j - i = (j - c) - (i - c) by ring]; exact dvd_sub b a
  inv_mem' := by
    rintro (i | i) a
    · exact dvd_neg.2 a
    · exact a

/-- `⟨r^d⟩`. -/
def R {n : ℕ} (d : ZMod n) : Subgroup (DihedralGroup n) where
  carrier := {x | match x with
    | .r i => d ∣ i
    | .sr _ => False}
  one_mem' := by rw [DihedralGroup.one_def]; exact dvd_zero d
  mul_mem' := by
    rintro (i | i) (j | j) a b <;> simp only [Set.mem_ofPred_eq, r_mul_r] at a b ⊢
    exact dvd_add a b
  inv_mem' := by
    rintro (i | i) a
    · exact dvd_neg.2 a
    · exact a.elim

section D
variable {n : ℕ} {d c i j : ZMod n}

@[simp] lemma r_mem : r i ∈ K d c ↔ d ∣ i := Iff.rfl
@[simp] lemma sr_mem : sr j ∈ K d c ↔ d ∣ j - c := Iff.rfl
@[simp] lemma r_memR : r i ∈ R d ↔ d ∣ i := Iff.rfl
@[simp] lemma sr_memR : sr j ∈ R d ↔ False := Iff.rfl
lemma sr_c : sr c ∈ K d c := by simp

lemma K_one : K (1 : ZMod n) c = ⊤ := by
  ext x; cases x <;> simp [one_dvd]

lemma K_gen (d c : ZMod n) : K d c = closure {r d, sr c} := by
  apply le_antisymm
  · have rm : ∀ i, d ∣ i → r i ∈ closure ({r d, sr c} : Set (DihedralGroup n)) := by
      rintro i ⟨t, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
      rw [← r_zpow]
      exact zpow_mem (subset_closure (by simp)) _
    rintro (i | j) h
    · exact rm i h
    · have : sr j = sr c * r (j - c) := by rw [sr_mul_r]; congr 1; ring
      rw [this]
      exact mul_mem (subset_closure (by simp)) (rm _ h)
  · rw [closure_le]
    rintro x (rfl | rfl)
    · exact dvd_refl d
    · exact sr_c

/-- The normal closure of `⟨r^b, s r^c⟩` in `⟨r^a, s r^c⟩` is `⟨r^{2a}, s r^c⟩`, if `2a ∣ b`. -/
lemma closure_K (a b c : ZMod n) (h : 2 * a ∣ b) : closureIn (K b c) (K a c) = K (2 * a) c := by
  apply le_antisymm
  · rw [closureIn, closure_le]
    rintro _ ⟨k, hk, x, hx, rfl⟩
    have key : ∀ i : ZMod n, a ∣ i → 2 * a ∣ 2 * i := fun i h => mul_dvd_mul_left 2 h
    rcases k with i | i <;> rcases x with j | j <;>
      simp only [SetLike.mem_coe, r_mem, sr_mem, inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r,
        sr_mul_sr] at hk hx ⊢
    · rw [show i + j + -i = j by ring]; exact h.trans hx
    · rw [show j - i + -i - c = (j - c) - 2 * i by ring]
      exact dvd_sub (h.trans hx) (key i hk)
    · rw [show i - (i + j) = -j by ring]; exact dvd_neg.2 (h.trans hx)
    · rw [show i - (j - i) - c = 2 * (i - c) - (j - c) by ring]
      exact dvd_sub (key _ hk) (h.trans hx)
  · have gen : ∀ t : ZMod n, sr (c + 2 * a * t) ∈ closureIn (K b c) (K a c) := by
      intro t
      refine subset_closure ⟨r (-(a * t)), ?_, sr c, sr_c, ?_⟩
      · exact dvd_neg.2 (dvd_mul_right a t)
      · rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring
    rintro (i | j) hm
    · obtain ⟨t, rfl⟩ := hm
      have : r (2 * a * t) = sr c * sr (c + 2 * a * t) := by rw [sr_mul_sr]; congr 1; ring
      rw [this]
      refine mul_mem ?_ (gen t)
      simpa using gen 0
    · obtain ⟨t, ht⟩ := hm
      have : j = c + 2 * a * t := by rw [← ht]; ring
      rw [this]; exact gen t

/-- The closure series of `⟨r^b, s⟩` while `2^j ∣ b`. -/
lemma series (b : ZMod n) : ∀ j : ℕ, (2 : ZMod n) ^ j ∣ b →
    closureTerm (K b 0) ⊤ j = K ((2 : ZMod n) ^ j) 0
  | 0, _ => by rw [pow_zero, K_one]; rfl
  | j + 1, h => by
    have h' : (2 : ZMod n) ^ j ∣ b := (pow_dvd_pow 2 j.le_succ).trans h
    show closureIn (K b 0) (closureTerm (K b 0) ⊤ j) = _
    rw [series b j h', pow_succ', closure_K _ _ _ (by rwa [← pow_succ'])]

/-- The closure series of `⟨s⟩ = K 0 0`. -/
lemma series0 (j : ℕ) : closureTerm (K (0 : ZMod n) 0) ⊤ j = K ((2 : ZMod n) ^ j) 0 :=
  series 0 j (dvd_zero _)

lemma K_eq_zero {d : ZMod n} : K d 0 = K 0 0 ↔ d = 0 := by
  constructor
  · intro h
    have : r d ∈ K d (0 : ZMod n) := dvd_refl d
    rw [h, r_mem, zero_dvd_iff] at this
    exact this
  · rintro rfl; rfl

lemma K_le {d e : ZMod n} (h : e ∣ d) : K d c ≤ K e c := by
  rintro (i | i) q
  exacts [h.trans q, h.trans q]

lemma card_K {m : ℕ} [NeZero n] (hm : m ∣ n) : Nat.card (K (m : ZMod n) 0) = 2 * (n / m) := by
  have mem : ∀ i : ZMod n, (m : ZMod n) ∣ i ↔ i ∈ AddSubgroup.zmultiples (m : ZMod n) := by
    intro i
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
      exact ⟨k, by rw [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [zsmul_eq_mul, mul_comm]⟩
  let S := AddSubgroup.zmultiples (m : ZMod n)
  let f : S ⊕ S → K (m : ZMod n) 0 := Sum.elim
    (fun i => ⟨r i.1, (mem _).2 i.2⟩) (fun i => ⟨sr i.1, by rw [sr_mem, sub_zero]; exact (mem _).2 i.2⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) h <;> have h := congrArg Subtype.val h <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr, r.injEq, sr.injEq, reduceCtorEq] at h
      · rw [Subtype.ext h]
      · rw [Subtype.ext h]
    · rintro ⟨(i | i), h⟩
      · exact ⟨.inl ⟨i, (mem _).1 h⟩, rfl⟩
      · rw [sr_mem, sub_zero] at h
        exact ⟨.inr ⟨i, (mem _).1 h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sum,
    Nat.card_zmultiples, ZMod.addOrderOf_coe m (NeZero.ne n), Nat.gcd_comm,
    Nat.gcd_eq_left hm, two_mul]

lemma card_s : Nat.card (K (0 : ZMod n) 0) = 2 := by
  have e : K (0 : ZMod n) 0 = zpowers (sr 0) := by
    ext x
    rw [mem_zp (by rw [sr_mul_sr, sub_zero, ← DihedralGroup.one_def])]
    cases x <;> simp [DihedralGroup.one_def, zero_dvd_iff, -r_zero]
  rw [e, Nat.card_zpowers, orderOf_sr]

/-- The automorphism `r ↦ r`, `s ↦ s r^k`. -/
def shiftD (k : ZMod n) : DihedralGroup n ≃* DihedralGroup n where
  toFun x := match x with
    | .r i => .r i
    | .sr j => .sr (j + k)
  invFun x := match x with
    | .r i => .r i
    | .sr j => .sr (j - k)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> simp only [r_mul_r, r_mul_sr, sr_mul_r,
      sr_mul_sr]
    · congr 1; ring
    · congr 1; ring
    · congr 1; ring

lemma shift_s (k : ZMod n) : (K (0 : ZMod n) 0).map (shiftD k).toMonoidHom = K 0 k := by
  ext x
  rw [mem_map_equiv]
  cases x <;> simp [shiftD, zero_dvd_iff, sub_eq_zero]

end D

/-! ### `D₆` and `Q₈` -/

lemma Z6 (S : AddSubgroup (ZMod 6)) :
    ∃ d : ZMod 6, (d = 0 ∨ d = 3 ∨ d = 2 ∨ d = 1) ∧ ∀ i, i ∈ S ↔ d ∣ i := by
  classical
  have key : ∀ s : Finset (ZMod 6), (0 : ZMod 6) ∈ s → (∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) →
      ∃ d : ZMod 6, (d = 0 ∨ d = 3 ∨ d = 2 ∨ d = 1) ∧ ∀ i, i ∈ s ↔ ∃ t, i = d * t := by
    decide
  obtain ⟨d, hd, h⟩ := key (Finset.univ.filter (· ∈ S)) (by simp [S.zero_mem])
    (fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact S.add_mem ha hb)
  exact ⟨d, hd, fun i => by simpa [Dvd.dvd] using h i⟩

instance (d c : ZMod 6) : DecidablePred (· ∈ K d c) := fun x => by
  cases x with
  | r i => exact decidable_of_iff (∃ t, i = d * t) Iff.rfl
  | sr j => exact decidable_of_iff (∃ t, j - c = d * t) Iff.rfl
instance (d : ZMod 6) : DecidablePred (· ∈ R d) := fun x => by
  cases x with
  | r i => exact decidable_of_iff (∃ t, i = d * t) Iff.rfl
  | sr j => exact decidable_of_iff False Iff.rfl

def list6 : List (Subgroup (DihedralGroup 6)) := [R 0, R 3, R 2, R 1, K 2 0, K 2 (-1), ⊤]

lemma R_normal {n : ℕ} (d : ZMod n) : (R d).Normal := ⟨fun x hx g => by
  rcases x with i | i
  swap; · exact hx.elim
  rcases g with j | j
  · rw [inv_r, r_mul_r, r_mul_r, show j + i + -j = i by ring]; exact hx
  · rw [inv_sr, sr_mul_r, sr_mul_sr, show j - (j + i) = -i by ring]; exact dvd_neg.2 hx⟩

lemma D6_sub_mem {H : Subgroup (DihedralGroup 6)} (hs : H.IsSubnormal) : H ∈ list6 := by
  let S : AddSubgroup (ZMod 6) :=
    { carrier := {i | r i ∈ H}
      zero_mem' := by show r 0 ∈ H; rw [← DihedralGroup.one_def]; exact one_mem H
      add_mem' := fun {a b} ha hb => by
        show r (a + b) ∈ H; rw [← r_mul_r]; exact mul_mem ha hb
      neg_mem' := fun {a} ha => by show r (-a) ∈ H; rw [← inv_r]; exact inv_mem ha }
  obtain ⟨d, hd, h⟩ := Z6 S
  have h : ∀ i, r i ∈ H ↔ d ∣ i := h
  by_cases refl : ∃ c, sr c ∈ H
  swap
  · have e : H = R d := by
      ext x; rcases x with i | j
      · exact h i
      · exact ⟨fun q => refl ⟨j, q⟩, False.elim⟩
    rcases hd with rfl | rfl | rfl | rfl <;> simp [e, list6]
  obtain ⟨c, hc⟩ := refl
  have e : H = K d c := by
    ext x; rcases x with i | j
    · exact h i
    · rw [sr_mem, ← h, ← sr_mul_sr]
      exact ⟨fun q => mul_mem hc q, fun q => (mul_mem_cancel_left hc).1 q⟩
  have c2 : ∀ c : ZMod 6, K 2 c = K 2 0 ∨ K 2 c = K 2 (-1) := by
    intro c
    have key : ∀ c : ZMod 6, (∃ t, c = 2 * t) ∨ (∃ t, c + 1 = 2 * t) := by decide
    have move : ∀ a b : ZMod 6, (2 : ZMod 6) ∣ a - b → K 2 a = K 2 b := by
      intro a b q
      ext x; rcases x with i | j
      · rfl
      · rw [sr_mem, sr_mem, show j - b = (j - a) + (a - b) by ring]
        exact (dvd_add_left q).symm
    rcases key c with q | q
    · exact .inl (move _ _ (by rw [sub_zero]; exact q))
    · exact .inr (move _ _ (by rw [sub_neg_eq_add]; exact q))
  have refl2 : closureIn (K 0 c) (K 1 c) = K (2 : ZMod 6) c := by
    have := closure_K (1 : ZMod 6) 0 c (dvd_zero _)
    rwa [mul_one] at this
  rcases hd with rfl | rfl | rfl | rfl
  · exfalso
    have st : closureIn (K 0 c) (K 2 c) = K (2 : ZMod 6) c := by
      have q := closure_K (2 : ZMod 6) 0 c (dvd_zero _)
      have : K (2 * 2 : ZMod 6) c = K 2 c :=
        le_antisymm (K_le (by exact ⟨2, rfl⟩)) (K_le (by exact ⟨2, by decide⟩))
      rwa [this] at q
    refine not_subnormal (K 0 c) (K 2 c) (K_le (dvd_zero _)) (fun q => ?_) st (e ▸ hs)
    have : r (2 : ZMod 6) ∈ K (2 : ZMod 6) c := dvd_refl (2 : ZMod 6)
    rw [← q, r_mem, zero_dvd_iff] at this
    exact absurd this (by decide)
  · exfalso
    refine not_subnormal (K 3 c) ⊤ le_top (fun q => ?_) (top_le_iff.1 ?_) (e ▸ hs)
    · have : r (1 : ZMod 6) ∈ K (3 : ZMod 6) c := q ▸ mem_top _
      rw [r_mem] at this
      obtain ⟨t, ht⟩ := this
      revert ht; revert t; decide
    · have big : K (2 : ZMod 6) c ≤ closureIn (K 3 c) ⊤ := by
        rw [← refl2, closureIn, closureIn]
        refine closure_mono ?_
        rintro _ ⟨k, -, x, hx, rfl⟩
        exact ⟨k, mem_top _, x, K_le (dvd_zero _) hx, rfl⟩
      have rot : ∀ i : ZMod 6, r i ∈ closureIn (K 3 c) ⊤ := by
        intro i
        have split : r i = r (3 * i) * r (2 * -i) := by rw [r_mul_r]; congr 1; ring
        rw [split]
        exact mul_mem (le_closureIn _ _ (dvd_mul_right _ _)) (big (dvd_mul_right _ _))
      rintro (i | j) -
      · exact rot i
      · have split : sr j = sr c * r (j - c) := by rw [sr_mul_r]; congr 1; ring
        rw [split]
        exact mul_mem (le_closureIn _ _ sr_c) (rot _)
  · rcases c2 c with q | q <;> simp [e, q, list6]
  · simp [e, K_one, list6]

lemma list6_normal : ∀ H ∈ list6, H.Normal := by
  have k2 : ∀ c : ZMod 6, (K (2 : ZMod 6) c).Normal := by
    intro c
    refine ⟨fun x hx g => ?_⟩
    have two : ∀ t : ZMod 6, (2 : ZMod 6) ∣ 2 * t := fun t => dvd_mul_right _ _
    rcases g with i | i <;> rcases x with j | j <;>
      simp only [r_mem, sr_mem, inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] at hx ⊢
    · rwa [show i + j + -i = j by ring]
    · rw [show j - i + -i - c = (j - c) - 2 * i by ring]; exact dvd_sub hx (two _)
    · rw [show i - (i + j) = -j by ring]; exact dvd_neg.2 hx
    · rw [show i - (j - i) - c = 2 * (i - c) - (j - c) by ring]; exact dvd_sub (two _) hx
  intro H h
  simp only [list6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [R_normal _, R_normal _, R_normal _, R_normal _, k2 _, k2 _, inferInstance]

lemma list6_nodup : list6.Nodup := by
  classical
  let f : Subgroup (DihedralGroup 6) → Finset (DihedralGroup 6) :=
    fun H => Finset.univ.filter (fun x => x ∈ H)
  have e : ∀ (H : Subgroup (DihedralGroup 6)) (F : Finset (DihedralGroup 6)),
      (∀ x, x ∈ F ↔ x ∈ H) → f H = F := fun H F h => by
    ext x; simp [f, h]
  apply List.Nodup.of_map f
  have q : list6.map f = [Finset.univ.filter (· ∈ R (0 : ZMod 6)),
      Finset.univ.filter (· ∈ R (3 : ZMod 6)), Finset.univ.filter (· ∈ R (2 : ZMod 6)),
      Finset.univ.filter (· ∈ R (1 : ZMod 6)), Finset.univ.filter (· ∈ K (2 : ZMod 6) 0),
      Finset.univ.filter (· ∈ K (2 : ZMod 6) (-1)), Finset.univ] := by
    simp only [list6, List.map_cons, List.map_nil]
    rw [e (R 0) (Finset.univ.filter (· ∈ R (0 : ZMod 6))) (by simp),
      e (R 3) (Finset.univ.filter (· ∈ R (3 : ZMod 6))) (by simp),
      e (R 2) (Finset.univ.filter (· ∈ R (2 : ZMod 6))) (by simp),
      e (R 1) (Finset.univ.filter (· ∈ R (1 : ZMod 6))) (by simp),
      e (K 2 0) (Finset.univ.filter (· ∈ K (2 : ZMod 6) 0)) (by simp),
      e (K 2 (-1)) (Finset.univ.filter (· ∈ K (2 : ZMod 6) (-1))) (by simp),
      e ⊤ Finset.univ (by simp)]
  rw [q]
  exact of_decide_eq_true (by rfl)

lemma count {G : Type*} [Group G] (l : List (Subgroup G)) (nd : l.Nodup)
    (h : ∀ H : Subgroup G, H.IsSubnormal ↔ H ∈ l) :
    {H : Subgroup G | H.IsSubnormal}.ncard = l.length := by
  classical
  have : {H : Subgroup G | H.IsSubnormal} = (l.toFinset : Set (Subgroup G)) := by
    ext H; simp [h]
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]

/-- `x.grp.series.subnormal-series.05.solution` -/
theorem ex05 :
    -- (a)
    ((∀ H : Subgroup (Perm (Fin 4)), H.IsSubnormal ↔
        H ∈ [⊤, A 4, V, ⊥, zpowers d1, zpowers d2, zpowers d3]) ∧
      {H : Subgroup (Perm (Fin 4)) | H.IsSubnormal}.ncard = 7 ∧
      IsDefect (⊤ : Subgroup (Perm (Fin 4))) 0 ∧ IsDefect (A 4) 1 ∧ IsDefect V 1 ∧
      IsDefect (⊥ : Subgroup (Perm (Fin 4))) 1 ∧
      IsDefect (zpowers d1) 2 ∧ IsDefect (zpowers d2) 2 ∧ IsDefect (zpowers d3) 2) ∧
    -- (b)
    ((∀ H : Subgroup (A 4), H.IsSubnormal ↔
        H ∈ [⊤, VA, ⊥, (zpowers d1).subgroupOf (A 4), (zpowers d2).subgroupOf (A 4),
          (zpowers d3).subgroupOf (A 4)]) ∧
      {H : Subgroup (A 4) | H.IsSubnormal}.ncard = 6 ∧
      IsDefect (⊤ : Subgroup (A 4)) 0 ∧ IsDefect VA 1 ∧ IsDefect (⊥ : Subgroup (A 4)) 1 ∧
      IsDefect ((zpowers d1).subgroupOf (A 4)) 2 ∧ IsDefect ((zpowers d2).subgroupOf (A 4)) 2 ∧
      IsDefect ((zpowers d3).subgroupOf (A 4)) 2) ∧
    -- (c)
    ((∀ H : Subgroup (DihedralGroup 6), H.IsSubnormal ↔ H.Normal) ∧
      (∀ H : Subgroup (DihedralGroup 6), H.Normal ↔ H ∈ list6) ∧
      {H : Subgroup (DihedralGroup 6) | H.IsSubnormal}.ncard = 7 ∧
      IsDefect (⊤ : Subgroup (DihedralGroup 6)) 0 ∧
      (∀ H ∈ list6, H ≠ ⊤ → IsDefect H 1)) ∧
    -- (d)
    (∀ H : Subgroup (QuaternionGroup 2), H.Normal ∧ H.IsSubnormal ∧ ∃ d ≤ 1, IsDefect H d) := by
  have s4 : ∀ H : Subgroup (Perm (Fin 4)), H.IsSubnormal ↔ H ∈ listS := by
    refine fun H => ⟨S4_sub_mem, fun h => ?_⟩
    simp only [listS, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.top, A_normal.isSubnormal, V_normal.isSubnormal, .bot, subnormal_of_chain C1d.1,
      subnormal_of_chain C2d.1, subnormal_of_chain C3d.1]
  have dA1 := A4C C1 C1_le d1 (swap 0 1 * swap 1 2) (mem_zpowers _)
    (by rw [mem_alternatingGroup]; decide) (by rw [mem_alternatingGroup]; decide)
    (by rw [m1]; decide)
  have dA2 := A4C C2 C2_le d2 (swap 0 1 * swap 1 2) (mem_zpowers _)
    (by rw [mem_alternatingGroup]; decide) (by rw [mem_alternatingGroup]; decide)
    (by rw [m2]; decide)
  have dA3 := A4C C3 C3_le d3 (swap 0 1 * swap 1 2) (mem_zpowers _)
    (by rw [mem_alternatingGroup]; decide) (by rw [mem_alternatingGroup]; decide)
    (by rw [m3]; decide)
  have hVA : VA.Normal := (A4N _).2 (by simp)
  have a4 : ∀ H : Subgroup (A 4), H.IsSubnormal ↔ H ∈ listA := by
    refine fun H => ⟨A4_sub_mem, fun h => ?_⟩
    simp only [listA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.top, hVA.isSubnormal, .bot, subnormal_of_chain dA1.1, subnormal_of_chain dA2.1,
      subnormal_of_chain dA3.1]
  have d6 : ∀ H : Subgroup (DihedralGroup 6), H.IsSubnormal ↔ H ∈ list6 :=
    fun H => ⟨D6_sub_mem, fun h => (list6_normal H h).isSubnormal⟩
  have VA_ne : VA ≠ ⊤ := fun h => by
    have m : swap (0 : Fin 4) 1 * swap 1 2 ∈ A 4 := by rw [mem_alternatingGroup]; decide
    have : (⟨_, m⟩ : A 4) ∈ VA := h ▸ mem_top _
    change (swap (0 : Fin 4) 1 * swap 1 2) ∈ V at this
    rw [mem_V] at this; clear m; revert this; decide
  refine ⟨⟨s4, count _ listS_nodup s4, defect_top, defect_one A_normal A_ne_top,
      defect_one V_normal V_ne_top, defect_one inferInstance bot_ne_top4, C1d, C2d, C3d⟩,
    ⟨a4, count _ listA_nodup a4, defect_top, defect_one hVA VA_ne,
      defect_one inferInstance fun h => VA_ne (top_le_iff.1 (h ▸ bot_le)), dA1, dA2, dA3⟩,
    ⟨fun H => ⟨fun h => list6_normal H (D6_sub_mem h), fun h => h.isSubnormal⟩,
      fun H => ⟨fun h => D6_sub_mem h.isSubnormal, list6_normal H⟩, count _ list6_nodup d6,
      defect_top, fun H h ne => defect_one (list6_normal H h) ne⟩, fun H => ?_⟩
  have q8 : ∀ g h : QuaternionGroup 2, g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ := by decide
  have n : H.Normal := ⟨fun x hx g => by
    rcases q8 g x with e | e <;> rw [e]
    exacts [hx, inv_mem hx]⟩
  refine ⟨n, n.isSubnormal, ?_⟩
  by_cases t : H = ⊤
  · exact ⟨0, by omega, t ▸ defect_top⟩
  · exact ⟨1, le_rfl, defect_one n t⟩

/-- `x.grp.series.subnormal-series.06.solution` -/
theorem ex06 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.IsSubnormal → H.index.Prime → H.Normal) ∧
    ((zpowers (swap (0 : Fin 3) 1)).index = 3 ∧ ¬(zpowers (swap (0 : Fin 3) 1)).Normal) := by
  constructor
  · intro G _ H hs hp
    have le : H ≤ closureIn H ⊤ := le_closureIn H ⊤
    have mul := relIndex_mul_index le
    have nn := closureIn_normal H ⊤
    rcases hp.eq_one_or_self_of_dvd _ (Dvd.intro_left _ mul) with q | q
    · exfalso
      rw [index_eq_one] at q
      obtain ⟨d, hd⟩ := isSubnormal_iff_chain.1 hs
      have all : ∀ j, closureTerm H ⊤ j = ⊤ := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => exact (congrArg (closureIn H) ih).trans q
      have : H = ⊤ := (hasChain_iff.1 hd).symm.trans (all d)
      rw [this, index_top] at hp
      exact Nat.not_prime_one hp
    · rw [q] at mul
      have one : H.relIndex (closureIn H ⊤) = 1 :=
        Nat.eq_of_mul_eq_mul_right hp.pos (by rw [one_mul]; exact mul)
      have e : closureIn H ⊤ = H := le_antisymm (relIndex_eq_one.1 one) le
      rw [e] at nn
      exact ⟨fun x hx g => nn.conj_mem ⟨x, mem_top x⟩ (mem_subgroupOf.2 hx) ⟨g, mem_top g⟩⟩
  · have o : orderOf (swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
    constructor
    · have := (zpowers (swap (0 : Fin 3) 1)).card_mul_index
      rw [Nat.card_zpowers, o, Nat.card_perm, Nat.card_fin] at this
      have f : Nat.factorial 3 = 6 := rfl
      omega
    · intro n
      have := n.conj_mem _ (mem_zpowers _) (swap 1 2)
      rw [mem_zp (by decide)] at this
      revert this; decide

lemma b_facts : (zpowers (swap (0 : Fin 4) 1)) ∉ listS := by
  intro h
  have m : swap (0 : Fin 4) 1 ∈ zpowers (swap (0 : Fin 4) 1) := mem_zpowers _
  have lt : zpowers (swap (0 : Fin 4) 1) ≠ ⊤ := fun q => by
    have : swap (1 : Fin 4) 2 ∈ zpowers (swap (0 : Fin 4) 1) := q ▸ mem_top _
    rw [mem_zp (by decide)] at this; revert this; decide
  simp only [listS, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with q | q | q | q | q | q | q
  · exact lt q
  · rw [q, mem_alternatingGroup] at m; revert m; decide
  · rw [q] at m; revert m; decide
  · rw [q, mem_bot] at m; revert m; decide
  · rw [q, m1] at m; revert m; decide
  · rw [q, m2] at m; revert m; decide
  · rw [q, m3] at m; revert m; decide

/-- `x.grp.series.subnormal-series.07.solution` -/
theorem ex07 :
    -- (a)
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.IsSubnormal → H ≤ K →
      (H.subgroupOf K).IsSubnormal) ∧
    -- (b): the witness, hence the negation
    ((∃ H K : Subgroup (Perm (Fin 4)), H = zpowers (swap 0 1) ∧
        K = closure {swap 0 1, swap 2 3} ∧ H ≤ K ∧ (H.subgroupOf K).Normal ∧
        (H.subgroupOf K).IsSubnormal ∧ ¬H.IsSubnormal) ∧
      (∀ (G : Type*) [Group G] (H K : Subgroup G), H ≤ K → (H.subgroupOf K).IsSubnormal →
        K.IsSubnormal → H.IsSubnormal)) ∧
    -- (c)
    (∀ (G : Type*) [Group G] (H : Subgroup G) (d : ℕ) (g : G), H.IsSubnormal → IsDefect H d →
      (H.map (MulAut.conj g).toMonoidHom).IsSubnormal ∧
        IsDefect (H.map (MulAut.conj g).toMonoidHom) d) := by
  refine ⟨fun G _ H K h _ => h.subgroupOf, ⟨?_, fun G _ H K le h k => h.trans le k⟩,
    fun G _ H d g _ hd => ?_⟩
  · have le : zpowers (swap (0 : Fin 4) 1) ≤ closure {swap 0 1, swap 2 3} :=
      zpowers_le.2 (subset_closure (by simp))
    have comm : closure ({swap 0 1, swap 2 3} : Set (Perm (Fin 4))) ≤
        centralizer {swap 0 1} := by
      rw [closure_le]
      rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
      show swap (0 : Fin 4) 1 * swap 0 1 = swap 0 1 * swap 0 1
      rfl
      show swap (2 : Fin 4) 3 * swap 0 1 = swap 0 1 * swap 2 3
      decide
    have n : ((zpowers (swap (0 : Fin 4) 1)).subgroupOf
        (closure {swap 0 1, swap 2 3})).Normal := by
      refine ⟨fun x hx g => ?_⟩
      rw [mem_subgroupOf] at hx ⊢
      have c : Commute (g : Perm (Fin 4)) x := by
        obtain ⟨k, hk⟩ := hx
        rw [← hk]
        exact Commute.zpow_right (mem_centralizer_singleton_iff.1 (comm g.2)) k
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      rw [c.eq, mul_inv_cancel_right]; exact hx
    exact ⟨_, _, rfl, rfl, le, n, n.isSubnormal, fun h => b_facts (S4_sub_mem h)⟩
  · have := defect_equiv (MulAut.conj g) hd
    exact ⟨subnormal_of_chain this.1, this⟩

/-! ### Finite `p`-groups -/

lemma pchain {G : Type*} [Group G] [Finite G] {p n : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ n) :
    ∀ (k : ℕ) (H : Subgroup G) (m : ℕ), Nat.card H = p ^ m → n - m = k →
      ∃ t ≤ k, HasChain H ⊤ t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H m hm hk
    by_cases t : H = ⊤
    · exact ⟨0, Nat.zero_le _, chain_zero.2 t⟩
    have pg : IsPGroup p G := IsPGroup.of_card hG
    have : Group.IsNilpotent G := pg.isNilpotent
    have lt : H < normalizer (H : Set G) :=
      Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.2 t)
    have pp := (Fact.out : p.Prime)
    obtain ⟨m', hm', e⟩ := (Nat.dvd_prime_pow pp).1
      (hG ▸ (normalizer (H : Set G)).card_subgroup_dvd_card)
    have gt : p ^ m < p ^ m' := by
      rw [← hm, ← e]
      refine lt_of_le_of_ne (card_le_of_le lt.le) fun q => lt.ne ?_
      exact eq_of_le_of_card_ge lt.le q.ge
    have mm : m < m' := (Nat.pow_lt_pow_iff_right pp.one_lt).1 gt
    obtain ⟨s, hs, c⟩ := ih (n - m') (by omega) _ m' e rfl
    exact ⟨s + 1, by omega, chain_step c lt.le normal_in_normalizer⟩

lemma pdefect {G : Type*} [Group G] [Finite G] {p n m : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ n) (H : Subgroup G) (hm : Nat.card H = p ^ m) :
    H.IsSubnormal ∧ ∃ d ≤ n - m, IsDefect H d := by
  obtain ⟨t, ht, c⟩ := pchain hG _ H m hm rfl
  have s := subnormal_of_chain c
  obtain ⟨d, hd⟩ := defect_exists s
  exact ⟨s, d, (hd.2 c).trans ht, hd⟩

lemma card_D (N : ℕ) : Nat.card (DihedralGroup N) = 2 * N := DihedralGroup.nat_card

lemma card_D2 {n : ℕ} (hn : 1 ≤ n) : Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n := by
  rw [card_D, ← pow_succ', Nat.sub_add_cancel hn]

lemma two_zero {a j : ℕ} : (2 : ZMod (2 ^ a)) ^ j = 0 ↔ a ≤ j := by
  have : (2 : ZMod (2 ^ a)) ^ j = ((2 ^ j : ℕ) : ZMod (2 ^ a)) := by push_cast; rfl
  rw [this, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by omega)]

/-- `x.grp.series.subnormal-series.10.solution` -/
theorem ex10 :
    -- (a)
    (∀ (G : Type*) [Group G] [Finite G] (p n m : ℕ), p.Prime → Nat.card G = p ^ n →
      ∀ H : Subgroup G, Nat.card H = p ^ m → H.IsSubnormal ∧ ∃ d ≤ n - m, IsDefect H d) ∧
    -- (b)
    (∀ (G : Type*) [Group G] [Finite G] (p n : ℕ), p.Prime → Nat.card G = p ^ n → 2 ≤ n →
      ∀ H : Subgroup G, Nat.card H = p ^ 0 → H.Normal ∧ (∃ d ≤ 1, IsDefect H d) ∧
        ¬IsDefect H n) ∧
    -- (c)
    (∀ n : ℕ, 2 ≤ n → Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n ∧
      Nat.card (K (0 : ZMod (2 ^ (n - 1))) 0) = 2 ∧
      IsDefect (K (0 : ZMod (2 ^ (n - 1))) 0) (n - 1)) ∧
    -- defect `0` for `m = n`, defect `1` for `m = n - 1`
    (∀ (G : Type*) [Group G] [Finite G] (p n : ℕ), p.Prime → Nat.card G = p ^ n →
      ∀ H : Subgroup G, (Nat.card H = p ^ n → IsDefect H 0) ∧
        (1 ≤ n → Nat.card H = p ^ (n - 1) → IsDefect H 1)) ∧
    -- `p = 2` and every `1 ≤ m ≤ n - 1`
    (∀ n m : ℕ, 1 ≤ m → m ≤ n - 1 →
      Nat.card (K ((2 : ZMod (2 ^ (n - 1))) ^ (n - m)) 0) = 2 ^ m ∧
      IsDefect (K ((2 : ZMod (2 ^ (n - 1))) ^ (n - m)) 0) (n - m)) := by
  refine ⟨fun G _ _ p n m hp hG H hm => ?_, fun G _ _ p n hp hG hn H hm => ?_,
    fun n hn => ?_, fun G _ _ p n hp hG H => ?_, fun n m hm hmn => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact pdefect hG H hm
  · rw [pow_zero, card_eq_one] at hm
    subst hm
    have c : HasChain (⊥ : Subgroup G) ⊤ 1 := chain_normal inferInstance
    obtain ⟨d, hd⟩ := defect_exists (subnormal_of_chain c)
    refine ⟨inferInstance, ⟨d, hd.2 c, hd⟩, fun h => ?_⟩
    have := h.2 c
    omega
  · refine ⟨card_D2 (by omega), card_s, defect_iff_closure.2 ⟨?_, fun e he => ?_⟩⟩
    · show closureTerm _ ⊤ (n - 1) = _
      rw [series0, K_eq_zero, two_zero]
    · have he : closureTerm (K (0 : ZMod (2 ^ (n - 1))) 0) ⊤ e = K 0 0 := he
      rwa [series0, K_eq_zero, two_zero] at he
  · have : Fact p.Prime := ⟨hp⟩
    constructor
    · intro h
      have : H = ⊤ := eq_top_of_card_eq H (h.trans hG.symm)
      exact this ▸ defect_top
    · intro hn h
      have idx : H.index = p := by
        have := H.card_mul_index
        rw [h, hG] at this
        have e : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (this.trans e)
      have ne : H ≠ ⊤ := fun q => by
        rw [q, index_top] at idx; exact hp.one_lt.ne idx
      obtain ⟨-, d, hd, dd⟩ := pdefect hG H h
      have d0 : d ≠ 0 := fun q => ne (chain_zero.1 (q ▸ dd.1))
      have : d = 1 := by omega
      exact this ▸ dd
  · have npos : 2 ≤ n := by omega
    have cast : (2 : ZMod (2 ^ (n - 1))) ^ (n - m) = ((2 ^ (n - m) : ℕ) : ZMod (2 ^ (n - 1))) := by
      push_cast; rfl
    refine ⟨?_, defect_iff_closure.2 ⟨series _ _ dvd_rfl, fun e he => ?_⟩⟩
    · rw [cast, card_K (Nat.pow_dvd_pow 2 (by omega)), Nat.pow_div (by omega) (by omega),
        ← pow_succ']
      congr 1; omega
    · by_contra lt
      have lt : e < n - m := by omega
      have he : closureTerm (K ((2 : ZMod (2 ^ (n - 1))) ^ (n - m)) 0) ⊤ e =
        K ((2 : ZMod (2 ^ (n - 1))) ^ (n - m)) 0 := he
      rw [series _ e (pow_dvd_pow 2 lt.le)] at he
      have : r ((2 : ZMod (2 ^ (n - 1))) ^ e) ∈ K ((2 : ZMod (2 ^ (n - 1))) ^ e) 0 :=
        dvd_refl ((2 : ZMod (2 ^ (n - 1))) ^ e)
      rw [he, r_mem] at this
      obtain ⟨t, ht⟩ := this
      have := congrArg ((2 : ZMod (2 ^ (n - 1))) ^ (m - 1) * ·) ht
      beta_reduce at this
      rw [← mul_assoc, ← pow_add, ← pow_add,
        (two_zero (a := n - 1) (j := m - 1 + (n - m))).2 (by omega), zero_mul] at this
      exact absurd (two_zero.1 this) (by omega)

/-- `x.grp.series.subnormal-series.08.solution` -/
theorem ex08 :
    -- (a)
    (∀ (G : Type*) [Group G] (H N : Subgroup G) [N.Normal], H.IsSubnormal →
      ((H : Set G) * (N : Set G) = (H ⊔ N : Subgroup G)) ∧ (H ⊔ N).IsSubnormal ∧
      ∀ d, IsDefect H d → ∃ e ≤ d, IsDefect (H ⊔ N) e) ∧
    -- (b): the witness, hence the negation
    (∃ H L : Subgroup (DihedralGroup 4), H = zpowers (sr 0) ∧ L = zpowers (r 1 * sr 0) ∧
      H.IsSubnormal ∧ L.IsSubnormal ∧ H ⊔ L = ⊤ ∧
      ¬∃ M : Subgroup (DihedralGroup 4), (M : Set (DihedralGroup 4)) = (H : Set _) * (L : Set _)) ∧
    -- (c)
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G) (d : ℕ), IsDefect H d →
      2 ^ d ≤ H.index) := by
  refine ⟨fun G _ H N _ h => ?_, ?_, fun G _ _ H d hd => ?_⟩
  · have e : (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H ⊔ N := by
      rw [comap_map_eq, QuotientGroup.ker_mk']
    have up : ∀ d, HasChain H ⊤ d → HasChain (H ⊔ N) ⊤ d := fun d c =>
      e ▸ chain_comap _ (chain_map _ (QuotientGroup.mk'_surjective N) c)
    obtain ⟨k, hk⟩ := isSubnormal_iff_chain.1 h
    refine ⟨(mul_normal H N).symm, subnormal_of_chain (up k hk), fun d hd => ?_⟩
    obtain ⟨e', he'⟩ := defect_exists (subnormal_of_chain (up d hd.1))
    exact ⟨e', he'.2 (up d hd.1), he'⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have o : ∀ j : ZMod 4, orderOf (sr j : DihedralGroup 4) = 2 := fun j => orderOf_sr j
    have sn : ∀ j : ZMod 4, (zpowers (sr j : DihedralGroup 4)).IsSubnormal := fun j =>
      (pdefect (p := 2) (n := 3) (m := 1) (by rw [card_D]; norm_num) _
        (by rw [Nat.card_zpowers, o, pow_one])).1
    have e : (r 1 * sr 0 : DihedralGroup 4) = sr 3 := by decide
    refine ⟨_, _, rfl, rfl, sn 0, e ▸ sn 3, ?_, ?_⟩
    · rw [e, eq_top_iff, ← K_one (c := (0 : ZMod 4)), K_gen, closure_le]
      have a : (sr 0 : DihedralGroup 4) ∈ zpowers (sr 0) ⊔ zpowers (sr 3) :=
        Subgroup.mem_sup_left (mem_zpowers _)
      have b : (sr 3 : DihedralGroup 4) ∈ zpowers (sr 0) ⊔ zpowers (sr 3) :=
        Subgroup.mem_sup_right (mem_zpowers _)
      rintro x (rfl | rfl)
      · have q : (r 1 : DihedralGroup 4) = sr 3 * sr 0 := by decide
        rw [q]; exact mul_mem b a
      · exact a
    · rintro ⟨M, hM⟩
      rw [e] at hM
      have s0 : (sr 0 : DihedralGroup 4) * sr 0 = 1 := by decide
      have s3 : (sr 3 : DihedralGroup 4) * sr 3 = 1 := by decide
      have mem : ∀ x, x ∈ M ↔ ∃ a, (a = 1 ∨ a = sr 0) ∧ ∃ b, (b = 1 ∨ b = sr 3) ∧ a * b = x := by
        intro x
        rw [← SetLike.mem_coe, hM, Set.mem_mul]
        simp only [SetLike.mem_coe, mem_zp s0, mem_zp s3]
      have a : (r 3 : DihedralGroup 4) ∈ M :=
        (mem _).2 ⟨sr 0, .inr rfl, sr 3, .inr rfl, by decide⟩
      have b := (mem _).1 (mul_mem a a)
      obtain ⟨x, hx, y, hy, q⟩ := b
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> revert q <;> decide
  · have dc := defect_iff_closure.1 hd
    have eq : closureTerm H ⊤ d = H := dc.1
    have strict : ∀ i < d, closureTerm H ⊤ (i + 1) < closureTerm H ⊤ i := fun i hi => by
      refine lt_of_le_of_ne (closureTerm_succ_le le_top i) fun q => ?_
      have := (closureTerm_stable q.symm hi.le).symm.trans eq
      exact hi.not_ge (dc.2 this)
    have ind : ∀ i ≤ d, 2 ^ i ≤ (closureTerm H ⊤ i).index := by
      intro i
      induction i with
      | zero =>
        intro _
        exact Nat.one_le_iff_ne_zero.2 (closureTerm H ⊤ 0).index_ne_zero_of_finite
      | succ i ih =>
        intro hi
        have lt := strict i (by omega)
        have two : 2 ≤ (closureTerm H ⊤ (i + 1)).relIndex (closureTerm H ⊤ i) := by
          have ne0 : (closureTerm H ⊤ (i + 1)).relIndex (closureTerm H ⊤ i) ≠ 0 :=
            index_ne_zero_of_finite
          have ne1 : (closureTerm H ⊤ (i + 1)).relIndex (closureTerm H ⊤ i) ≠ 1 := fun q =>
            lt.not_ge (relIndex_eq_one.1 q)
          omega
        rw [pow_succ', ← relIndex_mul_index lt.le]
        exact Nat.mul_le_mul two (ih (by omega))
    have := ind d le_rfl
    rwa [eq] at this

/-- `x.grp.series.subnormal-series.09.solution` -/
theorem ex09 :
    -- the lines A to G, with `C = H_{d-2}`, `L = H_{d-1}`
    (∀ (G : Type*) [Group G] [Finite G] (H L C : Subgroup G) (e : ℕ) (hHL : H ≤ L) (hLC : L ≤ C),
      (H.subgroupOf L).Normal → (L.subgroupOf C).Normal → HasChain C ⊤ e →
      (Nat.card H).Coprime H.index →
      (∀ K : Subgroup G, K ≤ L → Nat.card K = Nat.card H →
        -- A
        ∀ [(H.subgroupOf L).Normal],
        (∃ _ : (H.subgroupOf K).Normal,
          Nonempty ((K.subgroupOf L).map (QuotientGroup.mk' (H.subgroupOf L)) ≃*
            K ⧸ H.subgroupOf K)) ∧
        Nat.card ((K.subgroupOf L).map (QuotientGroup.mk' (H.subgroupOf L))) ∣ Nat.card H ∧
        -- B
        Nat.card ((K.subgroupOf L).map (QuotientGroup.mk' (H.subgroupOf L))) ∣ H.relIndex L ∧
        H.relIndex L ∣ H.index ∧ H.index = L.index * H.relIndex L ∧
        -- C
        (K.subgroupOf L).map (QuotientGroup.mk' (H.subgroupOf L)) = ⊥ ∧ K = H) ∧
      -- D
      (∀ K : Subgroup L, Nat.card K = Nat.card H → K = H.subgroupOf L) ∧
      (H.subgroupOf L).Characteristic ∧
      -- E
      (H.subgroupOf C).Normal ∧
      -- G
      HasChain H ⊤ (e + 1)) ∧
    -- line X is false in general
    (∃ H L C : Subgroup (DihedralGroup 4), H ≤ L ∧ L ≤ C ∧ (H.subgroupOf L).Normal ∧
      (L.subgroupOf C).Normal ∧ ¬(H.subgroupOf C).Normal) ∧
    -- line Y is false in general
    (∃ H : Subgroup (Multiplicative (ZMod 6)), H.IsSubnormal ∧ (Nat.card H).Coprime H.index ∧
      ¬∃ p k : ℕ, p.Prime ∧ Nat.card H = p ^ k) := by
  refine ⟨fun G _ _ H L C e hHL hLC nHL nLC cC cop => ?_, ?_, ?_⟩
  · have rdvd : H.relIndex L ∣ H.index := relIndex_dvd_index_of_le hHL
    have cardL : Nat.card (H.subgroupOf L) = Nat.card H :=
      Nat.card_congr (subgroupOfEquivOfLe hHL).toEquiv
    have main : ∀ K : Subgroup L, Nat.card K = Nat.card H →
        Nat.card (K.map (QuotientGroup.mk' (H.subgroupOf L))) ∣ Nat.card H ∧
        Nat.card (K.map (QuotientGroup.mk' (H.subgroupOf L))) ∣ H.relIndex L ∧
        K.map (QuotientGroup.mk' (H.subgroupOf L)) = ⊥ ∧ K = H.subgroupOf L := by
      intro K hK
      have d1 : Nat.card (K.map (QuotientGroup.mk' (H.subgroupOf L))) ∣ Nat.card H :=
        (K.card_map_dvd _).trans hK.dvd
      have d2 : Nat.card (K.map (QuotientGroup.mk' (H.subgroupOf L))) ∣ H.relIndex L := by
        rw [relIndex, index_eq_card]
        exact card_subgroup_dvd_card _
      have one := Nat.eq_one_of_dvd_coprimes cop d1 (d2.trans rdvd)
      have bot := (card_le_one_iff_eq_bot _).1 one.le
      have le := (Subgroup.map_eq_bot_iff _).1 bot
      rw [QuotientGroup.ker_mk'] at le
      exact ⟨d1, d2, bot, eq_of_le_of_card_ge le (by rw [cardL, hK])⟩
    have chr : (H.subgroupOf L).Characteristic :=
      characteristic_iff_map_eq.2 fun f =>
        (main _ (by rw [card_map_of_injective (f := f.toMonoidHom) f.injective, cardL])).2.2.2
    have nHC : (H.subgroupOf C).Normal := by
      apply (normal_subgroupOf_iff (hHL.trans hLC)).2
      intro x y hx hy
      let q := subgroupOfEquivOfLe hLC
      let a : MulAut L :=
        (q.symm.trans (MulAut.conjNormal (H := L.subgroupOf C) (⟨y, hy⟩ : C))).trans q
      have mem : a ⟨x, hHL hx⟩ ∈ (H.subgroupOf L).map a.toMonoidHom := ⟨⟨x, hHL hx⟩, hx, rfl⟩
      rw [characteristic_iff_map_eq.1 chr a] at mem
      exact mem
    refine ⟨fun K hKL hK _ => ?_, fun K hK => (main K hK).2.2.2, chr, nHC,
      chain_step cC (hHL.trans hLC) nHC⟩
    have cardK : Nat.card (K.subgroupOf L) = Nat.card H :=
      (Nat.card_congr (subgroupOfEquivOfLe hKL).toEquiv).trans hK
    obtain ⟨a, b, c, d⟩ := main _ cardK
    have KH : K = H := by
      have := congrArg (Subgroup.map L.subtype) d
      rwa [map_subgroupOf_eq_of_le hKL, map_subgroupOf_eq_of_le hHL] at this
    refine ⟨?_, a, b, rdvd, by rw [mul_comm, relIndex_mul_index hHL], c, KH⟩
    subst KH
    have s1 : Subsingleton ((K.subgroupOf L).map (QuotientGroup.mk' (K.subgroupOf L))) := by
      rw [c]; infer_instance
    have nK : (K.subgroupOf K).Normal := by rw [subgroupOf_self]; infer_instance
    have s2 : Subsingleton (K ⧸ K.subgroupOf K) := by
      exact QuotientGroup.subsingleton_iff.2 (subgroupOf_self K)
    have u1 : Unique ((K.subgroupOf L).map (QuotientGroup.mk' (K.subgroupOf L))) :=
      uniqueOfSubsingleton 1
    have u2 : Unique (K ⧸ K.subgroupOf K) := uniqueOfSubsingleton 1
    exact ⟨inferInstance, ⟨MulEquiv.ofUnique⟩⟩
  · have le1 : K (0 : ZMod 4) 0 ≤ K 2 0 := K_le (dvd_zero _)
    refine ⟨K 0 0, K 2 0, ⊤, le1, le_top, ?_, ?_, ?_⟩
    · have := closureIn_normal (K (0 : ZMod 4) 0) (K 1 0)
      have c : closureIn (K (0 : ZMod 4) 0) (K 1 0) = K 2 0 := by
        have := closure_K (1 : ZMod 4) 0 0 (dvd_zero _)
        rwa [mul_one] at this
      have n2 := closureIn_normal (K (0 : ZMod 4) 0) (K 2 0)
      have c2 : closureIn (K (0 : ZMod 4) 0) (K 2 0) = K 0 0 := by
        have := closure_K (2 : ZMod 4) 0 0 (dvd_zero _)
        rwa [show (2 : ZMod 4) * 2 = 0 by decide] at this
      rwa [c2] at n2
    · have n := closureIn_normal (K (0 : ZMod 4) 0) (K 1 0)
      have c : closureIn (K (0 : ZMod 4) 0) (K 1 0) = K 2 0 := by
        have := closure_K (1 : ZMod 4) 0 0 (dvd_zero _)
        rwa [mul_one] at this
      rwa [c, K_one] at n
    · intro n
      have := n.conj_mem ⟨sr 0, mem_top _⟩ (mem_subgroupOf.2 (sr_c (c := (0 : ZMod 4))))
        ⟨r 1, mem_top _⟩
      have q : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 2 := by decide
      rw [mem_subgroupOf] at this
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at this
      rw [q, sr_mem, sub_zero, zero_dvd_iff] at this
      exact absurd this (by decide)
  · have c6 : Nat.card (Multiplicative (ZMod 6)) = 6 := Nat.card_zmod 6
    refine ⟨⊤, .top, by rw [index_top]; exact Nat.coprime_one_right _, ?_⟩
    rintro ⟨p, k, hp, h⟩
    rw [card_top, c6] at h
    have two : 2 ∣ p ^ k := h ▸ by norm_num
    have three : 3 ∣ p ^ k := h ▸ by norm_num
    have a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow two)
    have b := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.prime_three.dvd_of_dvd_pow three)
    omega

/-- `x.grp.series.subnormal-series.11.solution` -/
theorem ex11 (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    -- (a)
    (∀ (P : Sylow p G) (H : Subgroup G), H.IsSubnormal →
      ∃ Q : Sylow p H, (Q : Subgroup H) = (P : Subgroup G).subgroupOf H) ∧
    -- (b)
    (∀ H : Subgroup G, H.IsSubnormal → (∃ k, Nat.card H = p ^ k) →
      ∀ P : Sylow p G, H ≤ (P : Subgroup G)) ∧
    -- (c)
    (∀ Q : Sylow p G, (Q : Subgroup G).IsSubnormal → (Q : Subgroup G).Normal) := by
  have pp := (Fact.out : p.Prime)
  have idx : ∀ (P : Sylow p G) (H : Subgroup G), H.IsSubnormal →
      ¬p ∣ (P : Subgroup G).relIndex H := by
    intro P H h
    induction h with
    | top => rw [relIndex_top_right]; exact P.not_dvd_index
    | step H L le _ n ih =>
      intro d
      apply ih
      have key : (P : Subgroup G).relIndex H ∣ (P : Subgroup G).relIndex L := by
        let Q : Subgroup L := (P : Subgroup G).subgroupOf L
        let N : Subgroup L := H.subgroupOf L
        have : N.Normal := n
        have a : Q.relIndex N ∣ Q.index := by
          have h1 := relIndex_mul_relIndex (Q ⊓ N) N (Q ⊔ N) inf_le_right le_sup_right
          have h2 := relIndex_mul_relIndex (Q ⊓ N) Q (Q ⊔ N) inf_le_left le_sup_left
          rw [inf_relIndex_right, relIndex_sup_right Q N] at h1
          rw [inf_relIndex_left] at h2
          have e : Q.relIndex N = Q.relIndex (Q ⊔ N) :=
            Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite
              (H := N.subgroupOf Q))) (show Q.relIndex N * N.relIndex Q = Q.relIndex (Q ⊔ N) * N.relIndex Q by
              rw [h1, ← h2, mul_comm])
          rw [e]
          exact relIndex_dvd_index_of_le le_sup_left
        have b : Q.relIndex N = (P : Subgroup G).relIndex H := by
          show ((P : Subgroup G).comap L.subtype).relIndex N = _
          rw [relIndex_comap]
          rw [show N.map L.subtype = H from map_subgroupOf_eq_of_le le]
        rwa [b] at a
      exact d.trans key
  have syl : ∀ (P : Sylow p G) (H : Subgroup G), H.IsSubnormal →
      ∃ Q : Sylow p H, (Q : Subgroup H) = (P : Subgroup G).subgroupOf H := by
    intro P H h
    have pg : IsPGroup p ((P : Subgroup G).subgroupOf H) := P.isPGroup.comap_subtype
    exact ⟨pg.toSylow (idx P H h), rfl⟩
  have inP : ∀ H : Subgroup G, H.IsSubnormal → (∃ k, Nat.card H = p ^ k) →
      ∀ P : Sylow p G, H ≤ (P : Subgroup G) := by
    rintro H h ⟨k, hk⟩ P
    have d : (P : Subgroup G).relIndex H ∣ p ^ k := hk ▸ index_dvd_card _
    obtain ⟨j, -, e⟩ := (Nat.dvd_prime_pow pp).1 d
    have one : (P : Subgroup G).relIndex H = 1 := by
      rcases j with _ | j
      · rw [e, pow_zero]
      · exact absurd (e ▸ dvd_pow_self p (Nat.succ_ne_zero j)) (idx P H h)
    exact relIndex_eq_one.1 one
  refine ⟨syl, inP, fun Q h => ?_⟩
  have card : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = Nat.card (Q : Subgroup G) := fun P =>
    by rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]
  have only : ∀ P : Sylow p G, P = Q := fun P => by
    have le := inP Q h ⟨_, Q.card_eq_multiplicity⟩ P
    exact Sylow.ext (eq_of_le_of_card_ge le (card P).le).symm
  have : Subsingleton (Sylow p G) := ⟨fun a b => (only a).trans (only b).symm⟩
  exact Q.normal_of_subsingleton

/-- The lemma, the whole series and parts (b), (c). -/
theorem ex12_series :
    -- the lemma, and the series for every `n`
    (∀ (n : ℕ) (a : ZMod n), closureIn (K (0 : ZMod n) 0) (K a 0) = K (2 * a) 0) ∧
    (∀ n j : ℕ, closureTerm (K (0 : ZMod n) 0) ⊤ j = K ((2 : ZMod n) ^ j) 0) ∧
    (∀ (n : ℕ) (d c : ZMod n), K d c = closure {r d, sr c}) ∧
    (∀ n : ℕ, K (0 : ZMod n) 0 = zpowers (sr 0)) ∧
    -- orders and stabilisation, `n = 2^k m` with `m` odd
    (∀ k m : ℕ, Odd m →
      (∀ j, j ≤ k → Nat.card (K ((2 : ZMod (2 ^ k * m)) ^ j) 0) * 2 ^ j = 2 * (2 ^ k * m)) ∧
      (∀ j, k ≤ j → K ((2 : ZMod (2 ^ k * m)) ^ j) 0 = K ((2 : ZMod (2 ^ k * m)) ^ k) 0) ∧
      Nat.card (K ((2 : ZMod (2 ^ k * m)) ^ k) 0) = 2 * m ∧
      -- (b), (c)
      ((K (0 : ZMod (2 ^ k * m)) 0).IsSubnormal ↔ m = 1) ∧
      (m = 1 → IsDefect (K (0 : ZMod (2 ^ k * m)) 0) k) ∧
      -- every reflection behaves the same way
      (∀ i : ZMod (2 ^ k * m), ((K (0 : ZMod (2 ^ k * m)) i).IsSubnormal ↔ m = 1) ∧
        (m = 1 → IsDefect (K (0 : ZMod (2 ^ k * m)) i) k))) := by
  refine ⟨fun n a => closure_K a 0 0 (dvd_zero _), fun n j => series0 j,
    fun n d c => K_gen d c, fun n => ?_, fun k m hm => ?_⟩
  · ext x
    rw [mem_zp (by rw [sr_mul_sr, sub_zero, ← DihedralGroup.one_def])]
    cases x <;> simp [DihedralGroup.one_def, zero_dvd_iff, -r_zero]
  have mpos : 0 < m := hm.pos
  have : NeZero (2 ^ k * m) := ⟨(Nat.mul_pos (pow_pos (by omega) _) mpos).ne'⟩
  have cast : ∀ j, (2 : ZMod (2 ^ k * m)) ^ j = ((2 ^ j : ℕ) : ZMod (2 ^ k * m)) := fun j => by
    push_cast; rfl
  have zero : ∀ j, (2 : ZMod (2 ^ k * m)) ^ j = 0 ↔ m = 1 ∧ k ≤ j := by
    intro j
    rw [cast, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have md : m ∣ 2 ^ j := (dvd_mul_left m _).trans h
      have cop : m.Coprime (2 ^ j) := (Nat.coprime_two_right.2 hm).pow_right j
      have m1 : m = 1 := Nat.eq_one_of_dvd_coprimes cop dvd_rfl md
      rw [m1, mul_one, Nat.pow_dvd_pow_iff_le_right (by omega)] at h
      exact ⟨m1, h⟩
    · rintro ⟨rfl, h⟩
      rw [mul_one]; exact pow_dvd_pow 2 h
  have card : ∀ j, j ≤ k →
      Nat.card (K ((2 : ZMod (2 ^ k * m)) ^ j) 0) * 2 ^ j = 2 * (2 ^ k * m) := by
    intro j hj
    have d : 2 ^ j ∣ 2 ^ k * m := (pow_dvd_pow 2 hj).mul_right m
    rw [cast, card_K d, mul_assoc, Nat.div_mul_cancel d]
  have stab : ∀ j, k ≤ j →
      K ((2 : ZMod (2 ^ k * m)) ^ j) 0 = K ((2 : ZMod (2 ^ k * m)) ^ k) 0 := by
    intro j hj
    refine le_antisymm (K_le (pow_dvd_pow 2 hj)) (K_le ?_)
    -- `2` is invertible modulo `m`
    obtain ⟨u, hu⟩ : ∃ u : ℕ, 2 * u % m = 1 % m := by
      obtain ⟨t, ht⟩ := hm
      refine ⟨t + 1, ?_⟩
      rw [show 2 * (t + 1) = 1 + m by omega, Nat.add_mod_right]
    have back : ∀ e, (2 : ZMod (2 ^ k * m)) ^ (k + e) * (u : ZMod (2 ^ k * m)) ^ e =
        (2 : ZMod (2 ^ k * m)) ^ k := by
      intro e
      have : ((2 ^ (k + e) * u ^ e : ℕ) : ZMod (2 ^ k * m)) = ((2 ^ k : ℕ) : ZMod (2 ^ k * m)) := by
        rw [ZMod.natCast_eq_natCast_iff, pow_add, mul_assoc, ← mul_pow]
        have q : (2 * u) ^ e ≡ 1 [MOD m] := by
          have : 2 * u ≡ 1 [MOD m] := hu
          simpa using this.pow e
        have := q.mul_left' (2 ^ k)
        rwa [mul_one] at this
      push_cast at this
      exact this
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨_, (back e).symm⟩
  have sub : (K (0 : ZMod (2 ^ k * m)) 0).IsSubnormal ↔ m = 1 := by
    rw [isSubnormal_iff_chain]
    simp only [hasChain_iff, series0, K_eq_zero, zero]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨k, h, le_rfl⟩⟩
  have def0 : m = 1 → IsDefect (K (0 : ZMod (2 ^ k * m)) 0) k := by
    intro h
    refine defect_iff_closure.2 ⟨?_, fun e he => ?_⟩
    · show closureTerm _ ⊤ k = _
      rw [series0, K_eq_zero, zero]; exact ⟨h, le_rfl⟩
    · have he : closureTerm (K (0 : ZMod (2 ^ k * m)) 0) ⊤ e = K 0 0 := he
      rw [series0, K_eq_zero, zero] at he
      exact he.2
  refine ⟨card, stab, ?_, sub, def0, fun i => ?_⟩
  · have := card k le_rfl
    have e : 2 * (2 ^ k * m) = (2 * m) * 2 ^ k := by ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) (this.trans e)
  · rw [← shift_s i]
    have d := fun h => defect_equiv (shiftD i) (def0 h)
    refine ⟨⟨fun h => sub.1 ?_, fun h => subnormal_of_chain (d h).1⟩, d⟩
    obtain ⟨t, c⟩ := isSubnormal_iff_chain.1 h
    have c' := chain_comap (shiftD i).toMonoidHom c
    rw [comap_map_eq_self_of_injective (f := (shiftD i).toMonoidHom) (shiftD i).injective] at c'
    exact subnormal_of_chain c'

/-- Part (a). -/
theorem ex12_small :
    -- `n = 4`
    (closureTerm (K (0 : ZMod 4) 0) ⊤ 1 = K 2 0 ∧ closureTerm (K (0 : ZMod 4) 0) ⊤ 2 = K 0 0 ∧
      IsDefect (K (0 : ZMod 4) 0) 2) ∧
    -- `n = 6`
    (closureTerm (K (0 : ZMod 6) 0) ⊤ 1 = K 2 0 ∧ Nat.card (K (2 : ZMod 6) 0) = 6 ∧
      (∀ j, 1 ≤ j → closureTerm (K (0 : ZMod 6) 0) ⊤ j = K 2 0) ∧
      ¬(K (0 : ZMod 6) 0).IsSubnormal) ∧
    -- `n = 8`
    (closureTerm (K (0 : ZMod 8) 0) ⊤ 1 = K 2 0 ∧ closureTerm (K (0 : ZMod 8) 0) ⊤ 2 = K 4 0 ∧
      closureTerm (K (0 : ZMod 8) 0) ⊤ 3 = K 0 0 ∧ IsDefect (K (0 : ZMod 8) 0) 3) ∧
    -- `n = 12`
    (closureTerm (K (0 : ZMod 12) 0) ⊤ 1 = K 2 0 ∧ closureTerm (K (0 : ZMod 12) 0) ⊤ 2 = K 4 0 ∧
      Nat.card (K (4 : ZMod 12) 0) = 6 ∧
      (∀ j, 2 ≤ j → closureTerm (K (0 : ZMod 12) 0) ⊤ j = K 4 0) ∧
      ¬(K (0 : ZMod 12) 0).IsSubnormal) := by
  obtain ⟨-, -, -, -, h⟩ := ex12_series
  have h4 := h 2 1 odd_one
  have h8 := h 3 1 odd_one
  have h6 := h 1 3 (by decide)
  have h12 := h 2 3 (by decide)
  refine ⟨⟨?_, ?_, h4.2.2.2.2.1 rfl⟩, ⟨?_, ?_, fun j hj => ?_, fun q => ?_⟩,
    ⟨?_, ?_, ?_, h8.2.2.2.2.1 rfl⟩, ⟨?_, ?_, ?_, fun j hj => ?_, fun q => ?_⟩⟩
  · rw [series0, pow_one]
  · rw [series0, show (2 : ZMod 4) ^ 2 = 0 by decide]
  · rw [series0, pow_one]
  · exact h6.2.2.1
  · rw [series0]; exact h6.2.1 j hj
  · exact absurd (h6.2.2.2.1.1 q) (by omega)
  · rw [series0, pow_one]
  · rw [series0, show (2 : ZMod 8) ^ 2 = 4 by decide]
  · rw [series0, show (2 : ZMod 8) ^ 3 = 0 by decide]
  · rw [series0, pow_one]
  · rw [series0, show (2 : ZMod 12) ^ 2 = 4 by decide]
  · exact h12.2.2.1
  · rw [series0]; exact h12.2.1 j hj
  · exact absurd (h12.2.2.2.1.1 q) (by omega)

/-- `x.grp.series.subnormal-series.12.solution` -/
theorem ex12 :
    -- part (a)
    (-- `n = 4`
    (closureTerm (K (0 : ZMod 4) 0) ⊤ 1 = K 2 0 ∧ closureTerm (K (0 : ZMod 4) 0) ⊤ 2 = K 0 0 ∧
      IsDefect (K (0 : ZMod 4) 0) 2) ∧
    -- `n = 6`
    (closureTerm (K (0 : ZMod 6) 0) ⊤ 1 = K 2 0 ∧ Nat.card (K (2 : ZMod 6) 0) = 6 ∧
      (∀ j, 1 ≤ j → closureTerm (K (0 : ZMod 6) 0) ⊤ j = K 2 0) ∧
      ¬(K (0 : ZMod 6) 0).IsSubnormal) ∧
    -- `n = 8`
    (closureTerm (K (0 : ZMod 8) 0) ⊤ 1 = K 2 0 ∧ closureTerm (K (0 : ZMod 8) 0) ⊤ 2 = K 4 0 ∧
      closureTerm (K (0 : ZMod 8) 0) ⊤ 3 = K 0 0 ∧ IsDefect (K (0 : ZMod 8) 0) 3) ∧
    -- `n = 12`
    (closureTerm (K (0 : ZMod 12) 0) ⊤ 1 = K 2 0 ∧ closureTerm (K (0 : ZMod 12) 0) ⊤ 2 = K 4 0 ∧
      Nat.card (K (4 : ZMod 12) 0) = 6 ∧
      (∀ j, 2 ≤ j → closureTerm (K (0 : ZMod 12) 0) ⊤ j = K 4 0) ∧
      ¬(K (0 : ZMod 12) 0).IsSubnormal)) ∧
    -- the lemma, the whole series, (b) and (c)
    (-- the lemma, and the series for every `n`
    (∀ (n : ℕ) (a : ZMod n), closureIn (K (0 : ZMod n) 0) (K a 0) = K (2 * a) 0) ∧
    (∀ n j : ℕ, closureTerm (K (0 : ZMod n) 0) ⊤ j = K ((2 : ZMod n) ^ j) 0) ∧
    (∀ (n : ℕ) (d c : ZMod n), K d c = closure {r d, sr c}) ∧
    (∀ n : ℕ, K (0 : ZMod n) 0 = zpowers (sr 0)) ∧
    -- orders and stabilisation, `n = 2^k m` with `m` odd
    (∀ k m : ℕ, Odd m →
      (∀ j, j ≤ k → Nat.card (K ((2 : ZMod (2 ^ k * m)) ^ j) 0) * 2 ^ j = 2 * (2 ^ k * m)) ∧
      (∀ j, k ≤ j → K ((2 : ZMod (2 ^ k * m)) ^ j) 0 = K ((2 : ZMod (2 ^ k * m)) ^ k) 0) ∧
      Nat.card (K ((2 : ZMod (2 ^ k * m)) ^ k) 0) = 2 * m ∧
      -- (b), (c)
      ((K (0 : ZMod (2 ^ k * m)) 0).IsSubnormal ↔ m = 1) ∧
      (m = 1 → IsDefect (K (0 : ZMod (2 ^ k * m)) 0) k) ∧
      -- every reflection behaves the same way
      (∀ i : ZMod (2 ^ k * m), ((K (0 : ZMod (2 ^ k * m)) i).IsSubnormal ↔ m = 1) ∧
        (m = 1 → IsDefect (K (0 : ZMod (2 ^ k * m)) i) k)))) :=
  ⟨ex12_small, ex12_series⟩

/-- `x.grp.series.subnormal-series.13.solution` -/
theorem ex13 :
    -- (a): in the infinite dihedral group `DihedralGroup 0`
    (orderOf (r 1 : DihedralGroup 0) = 0 ∧
      K (1 : ZMod 0) 0 = ⊤ ∧
      (∀ j : ℕ, K ((2 : ZMod 0) ^ j) 0 = closure {r ((2 : ZMod 0) ^ j), sr 0}) ∧
      (∀ j : ℕ, K ((2 : ZMod 0) ^ (j + 1)) 0 ≤ K ((2 : ZMod 0) ^ j) 0 ∧
        (K ((2 : ZMod 0) ^ (j + 1)) 0).relIndex (K ((2 : ZMod 0) ^ j) 0) = 2 ∧
        (K ((2 : ZMod 0) ^ j) 0).IsSubnormal ∧
        ∃ d ≤ j, IsDefect (K ((2 : ZMod 0) ^ j) 0) d) ∧
      (⨅ j : ℕ, K ((2 : ZMod 0) ^ j) 0) = zpowers (sr 0) ∧
      ¬(⨅ j : ℕ, K ((2 : ZMod 0) ^ j) 0).IsSubnormal) ∧
    -- (b)
    (∀ (G : Type*) [Group G] [Finite G] (S : Set (Subgroup G)), (∀ H ∈ S, H.IsSubnormal) →
      (sInf S).IsSubnormal) := by
  have s := ex12_series
  constructor
  · have sn : ∀ j : ℕ, HasChain (K ((2 : ZMod 0) ^ j) 0) ⊤ j := fun j =>
      series0 (n := 0) j ▸ ⟨closureTerm (K 0 0) ⊤, rfl, rfl, fun i _ =>
        ⟨closureTerm_succ_le le_top i, closureIn_normal _ _⟩⟩
    have ne : ∀ j : ℕ, (2 : ZMod 0) ^ j ≠ 0 := fun j =>
      pow_ne_zero (M₀ := ℤ) j (by omega : (2 : ℤ) ≠ 0)
    have inter : (⨅ j : ℕ, K ((2 : ZMod 0) ^ j) 0) = K 0 0 := by
      refine le_antisymm (fun x hx => ?_) (le_iInf fun j => K_le (dvd_zero _))
      rw [mem_iInf] at hx
      have zero : ∀ i : ℤ, (∀ j : ℕ, (2 : ℤ) ^ j ∣ i) → i = 0 := by
        intro i h
        refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i.natAbs) ?_
        rw [Int.natAbs_pow]
        exact Nat.lt_two_pow_self
      rcases x with i | i
      · rw [r_mem, zero_dvd_iff]; exact zero i fun j => hx j
      · rw [sr_mem, zero_dvd_iff, sub_zero]
        exact zero i fun j => by
          have := hx j
          rw [sr_mem, sub_zero] at this
          exact this
    refine ⟨orderOf_r_one, K_one, fun j => K_gen _ _, fun j => ?_, ?_, ?_⟩
    · have le : K ((2 : ZMod 0) ^ (j + 1)) 0 ≤ K ((2 : ZMod 0) ^ j) 0 :=
        K_le (pow_dvd_pow 2 j.le_succ)
      refine ⟨le, ?_, subnormal_of_chain (sn j), ?_⟩
      · rw [relIndex, index_eq_two_iff]
        refine ⟨⟨r ((2 : ZMod 0) ^ j), dvd_refl ((2 : ZMod 0) ^ j)⟩, fun b => ?_⟩
        have par : ∀ i : ℤ, (2 : ℤ) ^ j ∣ i →
            Xor ((2 : ℤ) ^ (j + 1) ∣ i + 2 ^ j) ((2 : ℤ) ^ (j + 1) ∣ i) ∧
            Xor ((2 : ℤ) ^ (j + 1) ∣ i - 2 ^ j) ((2 : ℤ) ^ (j + 1) ∣ i) := by
          rintro i ⟨t, rfl⟩
          have p : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by omega)
          have d : ∀ u : ℤ, (2 : ℤ) ^ (j + 1) ∣ 2 ^ j * u ↔ 2 ∣ u := fun u => by
            rw [pow_succ]; exact mul_dvd_mul_iff_left p
          rw [show (2 : ℤ) ^ j * t + 2 ^ j = 2 ^ j * (t + 1) by ring,
            show (2 : ℤ) ^ j * t - 2 ^ j = 2 ^ j * (t - 1) by ring, d, d, d]
          unfold Xor
          omega
        obtain ⟨x, hx⟩ := b
        simp only [mem_subgroupOf, Subgroup.coe_mul]
        rcases x with i | i
        · have hx : (2 : ℤ) ^ j ∣ (i : ℤ) := hx
          exact (par _ hx).1
        · have hx : (2 : ℤ) ^ j ∣ (i : ℤ) := by
            have := (sr_mem (d := (2 : ZMod 0) ^ j)).1 hx
            rw [sub_zero] at this
            exact this
          have q := (par _ hx).1
          rw [sr_mul_r, sr_mem, sr_mem, sub_zero, sub_zero]
          exact q
      · obtain ⟨d, hd⟩ := defect_exists (subnormal_of_chain (sn j))
        exact ⟨d, hd.2 (sn j), hd⟩
    · rw [inter]; exact s.2.2.2.1 0
    · rw [inter, isSubnormal_iff_chain]
      rintro ⟨d, hd⟩
      rw [hasChain_iff, series0, K_eq_zero] at hd
      exact ne d hd
  · intro G _ _ S h
    have key : ∀ T : Set (Subgroup G), T.Finite → (∀ H ∈ T, H.IsSubnormal) →
        (sInf T).IsSubnormal := by
      intro T fin
      induction T, fin using Set.Finite.induction_on with
      | empty => intro _; rw [sInf_empty]; exact .top
      | insert _ _ ih =>
        intro q
        rw [sInf_insert]
        exact (q _ (Set.mem_insert _ _)).inf (ih fun H hH => q H (Set.mem_insert_of_mem _ hH))
    exact key S (Set.toFinite S) h

/-- `x.grp.series.subnormal-series.14.solution` -/
theorem ex14 :
    (∀ H : Subgroup (Perm (Fin 5)), H.IsSubnormal ↔
      H = ⊤ ∨ H = alternatingGroup (Fin 5) ∨ H = ⊥) ∧
    IsDefect (⊤ : Subgroup (Perm (Fin 5))) 0 ∧ IsDefect (alternatingGroup (Fin 5)) 1 ∧
    IsDefect (⊥ : Subgroup (Perm (Fin 5))) 1 := by
  have N := Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive (le_refl 5)
  have strict := Arche.Lessons.Permutations.SymmetricNormal.alternatingStrictlyBetween (le_refl 5)
  have an : (alternatingGroup (Fin 5)).Normal := inferInstance
  refine ⟨fun H => ⟨fun h => ?_, ?_⟩, defect_top, defect_one an strict.2.ne,
    defect_one inferInstance (strict.1.trans strict.2).ne⟩
  · induction h with
    | top => exact .inl rfl
    | step H L le _ n ih =>
      rcases ih with rfl | rfl | rfl
      · have : H.Normal :=
          ⟨fun x hx g => n.conj_mem ⟨x, mem_top x⟩ (mem_subgroupOf.2 hx) ⟨g, mem_top g⟩⟩
        rcases (N H).1 this with q | q | q
        exacts [.inr (.inr q), .inr (.inl q), .inl q]
      · have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
        have e := map_subgroupOf_eq_of_le le
        rcases n.eq_bot_or_eq_top with q | q <;> rw [q] at e
        · rw [Subgroup.map_bot] at e; exact .inr (.inr e.symm)
        · rw [← MonoidHom.range_eq_map, range_subtype] at e; exact .inr (.inl e.symm)
      · exact .inr (.inr (le_bot_iff.1 le))
  · rintro (rfl | rfl | rfl)
    exacts [.top, an.isSubnormal, .bot]

end Arche.Lessons.Sol.L7.B15
