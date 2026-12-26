import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixShared
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.Dichotomy

namespace Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixCoset

open SixShared Subgroup Equiv.Perm

variable {G : Type*} [Group G]

/-- Inversion pairs the elements that it moves. If only the identity
were fixed, its support would have odd cardinality. -/
lemma involution (h : Nat.card G = 6) : ∃ s : G, orderOf s = 2 := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  let inv : Equiv.Perm G := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  have sq : inv^2 = 1 := Equiv.Perm.ext (fun x => inv_inv x)
  by_contra! no
  have sup : inv.supportFinset = Finset.univ.erase 1 := by
    ext x
    simp only [mem_supportFinset_iff,Finset.mem_erase,Finset.mem_univ,and_true]
    change x⁻¹ ≠ x ↔ x ≠ 1
    refine ⟨fun hn he => hn (by simp [he]),fun hn he => no x ?_⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact (congrArg (· * x) he.symm).trans (inv_mul_cancel x)) hn
  have even := two_dvd_card_supportFinset sq
  rw [sup,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    ← Nat.card_eq_fintype_card,h] at even
  omega

lemma outside (h : Nat.card G = 6) {s : G} (hs : orderOf s = 2) :
    ∃ y : G, y ∉ zpowers s := by
  by_contra! no
  have e := (eq_top_iff' _).mpr no
  have c := Nat.card_zpowers s
  rw [e,card_top,h,hs] at c
  contradiction

lemma abelian (h : Nat.card G = 6) {s : G} (hs : orderOf s = 2)
    (comm : Abelian G) : ∃ x : G, orderOf x = 6 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have ex : ∃ y : G, 2 < orderOf y := by
    by_contra! low
    obtain ⟨y,hy⟩ := outside h hs
    obtain ⟨_,sq,hc⟩ := Dichotomy.involutions low
    obtain ⟨K,_,_,card⟩ := Dichotomy.double sq hc (zpowers s) y hy
    rw [Nat.card_zpowers,hs] at card
    have d := K.card_subgroup_dvd_card
    rw [card,h] at d
    omega
  obtain ⟨y,hy⟩ := ex
  rcases cases_order h y with o|o|o|o
  · omega
  · omega
  · have c : Commute s y := comm _ _
    have co : Nat.Coprime (orderOf s) (orderOf y) := by rw [hs,o]; decide
    exact ⟨s*y,by rw [c.orderOf_mul_eq_mul_orderOf_of_coprime co,hs,o]⟩
  · exact ⟨y,o⟩

lemma pair_all (h : Nat.card G = 6) {s y : G} (hs : orderOf s = 2)
    (hy : y ∉ zpowers s) : closure {s,y} = ⊤ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let K := closure ({s,y} : Set G)
  have sk : s ∈ K := subset_closure (by simp)
  have yk : y ∈ K := subset_closure (by simp)
  have lt : zpowers s < K := lt_of_le_not_ge ((zpowers_le).mpr sk) (fun h => hy (h yk))
  have card := card_lt_of_lt lt
  rw [Nat.card_zpowers,hs] at card
  have ev := K.orderOf_dvd_natCard sk
  rw [hs] at ev
  have d := K.card_subgroup_dvd_card
  rw [h] at d
  apply K.eq_top_of_card_eq
  have le := Nat.le_of_dvd (by decide : 0 < 6) d
  rw [h]
  interval_cases n : Nat.card K <;> omega

lemma kernel (h : Nat.card G = 6) {s : G} (hs : orderOf s = 2)
    (nonab : ¬ Abelian G) : (zpowers s).normalCore = ⊥ := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let H := zpowers s
  have mem (x : G) (hx : x ∈ H) (ne : x ≠ 1) : x = s := by
    have e := (mem_zpowers_iff_mem_range_orderOf.mp hx)
    rw [hs] at e
    simp at e
    obtain ⟨i,hi,he⟩ := e
    interval_cases i <;> simp_all
  apply eq_bot_iff.mpr
  intro x hx
  by_contra ne
  have hx1 : x ≠ 1 := ne
  have sx : s ∈ H.normalCore := (mem x (H.normalCore_le hx) hx1) ▸ hx
  have central (g : G) : Commute g s := by
    have c := H.normalCore_normal.conj_mem s sx g
    have sn : s ≠ 1 := by intro e; simp [e] at hs
    have cn : g*s*g⁻¹ ≠ 1 := by simpa using sn
    exact mul_inv_eq_iff_eq_mul.mp (mem _ (H.normalCore_le c) cn)
  obtain ⟨y,hy⟩ := outside h hs
  have comm : IsMulCommutative (closure ({s,y} : Set G)) := by
    apply Subgroup.isMulCommutative_closure
    simp only [Set.Pairwise,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro a (rfl|rfl) b (rfl|rfl) hn
    · exact Commute.refl _
    · exact (central _).symm
    · exact central _
    · exact Commute.refl _
  rw [pair_all h hs hy] at comm
  apply nonab
  intro u v
  exact congrArg Subtype.val (mul_comm' (⟨u,mem_top _⟩ : (⊤ : Subgroup G)) ⟨v,mem_top _⟩)

lemma cosets (h : Nat.card G = 6) {s : G} (hs : orderOf s = 2)
    (nonab : ¬ Abelian G) : Nonempty (G ≃* S) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let H := zpowers s
  have size : Nat.card (G ⧸ H) = 3 := by
    have c := H.card_mul_index
    rw [show Nat.card H = 2 from (Nat.card_zpowers s).trans hs, h] at c
    change H.index = 3
    omega
  let e := Finite.equivFinOfCardEq size
  let φ := MulAction.toPermHom G (G ⧸ H)
  have inj : Function.Injective φ :=
    φ.ker_eq_bot_iff.mp (H.normalCore_eq_ker.symm.trans (kernel h hs nonab))
  have bij := inj.bijective_of_nat_card_le (by rw [Nat.card_perm,size,h]; decide)
  exact ⟨(MulEquiv.ofBijective φ bij).trans (Equiv.permCongrHom e)⟩

def perm (i : Fin 6) : S := ![1,ρ,ρ^2,σ,σ*ρ,σ*ρ^2] i

lemma onto : Function.Surjective perm := by
  have inj : Function.Injective perm := by
    intro i j h
    exact (show ∀ i j : Fin 6, (∀ k, perm i k = perm j k) → i=j by decide) i j
      (fun k => DFunLike.congr_fun h k)
  exact (inj.bijective_of_nat_card_le (by rw [cardS,Nat.card_fin])).2

set_option maxHeartbeats 800000 in
lemma permcheck (a b : S) : a^3 = 1 → a≠1 → b≠1 → b≠a → b≠a^2 →
    b^2=1 ∧ b*a*b⁻¹ = a⁻¹ := by
  obtain ⟨i,rfl⟩ := onto a
  obtain ⟨j,rfl⟩ := onto b
  revert i j
  simp only [ne_eq,Equiv.Perm.ext_iff]
  decide

lemma relations (e : G ≃* S) : Relations G := by
  intro a b ha hb
  have h3 : a^3 = 1 := by rw [← ha,pow_orderOf_eq_one]
  have an : a ≠ 1 := by intro eq; simp [eq] at ha
  have bn : b ≠ 1 := by rintro rfl; exact hb (one_mem _)
  have ba : b ≠ a := by rintro rfl; exact hb (mem_zpowers _)
  have b2 : b ≠ a^2 := by rintro rfl; exact hb (pow_mem (mem_zpowers _) _)
  obtain ⟨hs,ht⟩ := permcheck (e a) (e b) (by rw [← map_pow,h3,map_one])
    (by simpa using an) (by simpa using bn) (e.injective.ne ba)
    (by rw [← map_pow]; exact e.injective.ne b2)
  refine ⟨h3,e.injective ?_,e.injective ?_⟩
  · rw [map_pow,map_one,hs]
  · rw [map_mul,map_mul,map_inv,map_inv,ht]

theorem classify (h : Nat.card G = 6) : Classifies G := by
  obtain ⟨s,hs⟩ := involution h
  apply split_class h
  by_cases ha : Abelian G
  · exact Or.inl (abelian h hs ha)
  · obtain ⟨e⟩ := cosets h hs ha
    exact Or.inr ⟨⟨e⟩,relations e⟩

theorem certificate : (Nat.card C = 6 ∧ Nat.card S = 6 ∧ IsEmpty (C ≃* S)) ∧
    ∀ (H : Type*) [Group H], Nat.card H = 6 → Classifies H :=
  ⟨models,fun _ _ => classify⟩

end Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixCoset
