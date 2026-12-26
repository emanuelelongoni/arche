import Mathlib

namespace Arche.Lessons.Astra.ZooQuaternionGroup1.Lattice
open QuaternionGroup Subgroup

/-- Coordinates as in 'Arche.Lessons.Next.N11Portraits.QuaternionBody.matrixModel'. -/
abbrev Q := QuaternionGroup 2
abbrev z : Q := a 2
abbrev A : Q := a 1
abbrev B : Q := xa 0
abbrev C : Q := xa 3
abbrev Z := zpowers z

lemma size : Nat.card Q = 8 := by rw [Nat.card_eq_fintype_card]; exact QuaternionGroup.card

lemma casesQ (x : Q) :
    x = 1 ∨ x = z ∨ x = A ∨ x = A⁻¹ ∨ x = B ∨ x = B⁻¹ ∨ x = C ∨ x = C⁻¹ := by
  rcases x with (i | i) <;> change Fin 4 at i <;> fin_cases i <;> decide

lemma oz : orderOf z = 2 := orderOf_eq_prime (by decide) (by decide)
lemma oa : orderOf A = 4 := orderOf_a_one
lemma ob : orderOf B = 4 := orderOf_xa _
lemma oc : orderOf C = 4 := orderOf_xa _

lemma four {x : Q} (h : x ≠ 1) (hz : x ≠ z) : orderOf x = 4 ∧ x^2 = z := by
  rcases casesQ x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · contradiction
  all_goals exact ⟨by simp only [orderOf_inv,oa,ob,oc], by decide⟩

lemma only_two (x : Q) : orderOf x = 2 ↔ x = z := by
  refine ⟨fun ho => ?_,fun h => h.symm ▸ oz⟩
  by_contra hn
  have one : x ≠ 1 := fun e => by rw [e,orderOf_one] at ho; contradiction
  have := (four one hn).1
  omega

lemma zcard : Nat.card Z = 2 := (Nat.card_zpowers z).trans oz

lemma zmem (H : Subgroup Q) (h : H ≠ ⊥) : z ∈ H := by
  have hn : ∃ x ∈ H, x ≠ (1 : Q) := by
    by_contra! h'
    exact h (eq_bot_iff.mpr (fun x hx => mem_bot.mpr (h' x hx)))
  obtain ⟨x,hx,h1⟩ := hn
  by_cases hz : x = z
  · exact hz ▸ hx
  rw [← (four h1 hz).2]
  exact H.pow_mem hx 2

lemma zset (x : Q) : x ∈ Z ↔ x = 1 ∨ x = z := by
  rw [mem_zpowers_iff_mem_range_orderOf,oz,Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0,by decide,pow_zero _⟩
    · exact ⟨1,by decide,pow_one _⟩

lemma fourset {x : Q} (ho : orderOf x = 4) (y : Q) :
    y ∈ zpowers x ↔ y = 1 ∨ y = z ∨ y = x ∨ y = x⁻¹ := by
  have hn : x ≠ 1 := fun h => by rw [h,orderOf_one] at ho; contradiction
  have hz : x ≠ z := fun h => by rw [h,oz] at ho; contradiction
  have sq := (four hn hz).2
  have cube : x^3 = x⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← pow_succ,show 3+1 = orderOf x from ho.symm,pow_orderOf_eq_one]
  rw [mem_zpowers_iff_mem_range_orderOf,ho,Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [Finset.mem_range] at hk
    interval_cases k <;> simp [sq,cube]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,by decide,pow_zero _⟩
    · exact ⟨2,by decide,sq⟩
    · exact ⟨1,by decide,pow_one _⟩
    · exact ⟨3,by decide,cube⟩

lemma sizes (H : Subgroup Q) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 ∨ Nat.card H = 8 := by
  have h := H.card_subgroup_dvd_card
  rw [size] at h
  obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card H ∣ 2^3 from h)
  interval_cases k <;> simp [eq]

lemma middle (H : Subgroup Q) (h : Nat.card H = 4) :
    H = zpowers A ∨ H = zpowers B ∨ H = zpowers C := by
  have hn : ¬ H ≤ Z := fun he => by
    have := card_le_of_le he
    rw [h,zcard] at this
    contradiction
  obtain ⟨x,hx,hz⟩ := Set.not_subset.mp hn
  rw [SetLike.mem_coe,zset,not_or] at hz
  have eq : zpowers x = H := eq_of_le_of_card_ge (zpowers_le.mpr hx)
    (by rw [Nat.card_zpowers,(four hz.1 hz.2).1,h])
  rw [← eq]
  rcases casesQ x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [zpowers_inv,not_true_eq_false,false_and,and_false,true_or,or_true]

lemma classify (H : Subgroup Q) :
    H = ⊥ ∨ H = Z ∨ H = zpowers A ∨ H = zpowers B ∨ H = zpowers C ∨ H = ⊤ := by
  rcases sizes H with h | h | h | h
  · exact Or.inl (H.eq_bot_of_card_eq h)
  · have ne : H ≠ ⊥ := fun e => by rw [e,card_bot] at h; contradiction
    exact Or.inr (Or.inl (eq_of_le_of_card_ge (zpowers_le.mpr (zmem H ne))
      (by rw [h,zcard])).symm)
  · have := middle H h
    tauto
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (H.eq_top_of_card_eq (h.trans size.symm))))))

lemma count : Nat.card (Subgroup Q) = 6 := by
  classical
  let : Fintype (Subgroup Q) := Fintype.ofFinite _
  have univ : (Finset.univ : Finset (Subgroup Q)) = {⊥,Z,zpowers A,zpowers B,zpowers C,⊤} := by
    ext H
    simpa only [Finset.mem_univ,true_iff,Finset.mem_insert,Finset.mem_singleton] using classify H
  have ab : zpowers A ≠ zpowers B := fun h =>
    (by decide : ¬(A = 1 ∨ A = z ∨ A = B ∨ A = B⁻¹)) ((fourset ob A).mp (h ▸ mem_zpowers A))
  have ac : zpowers A ≠ zpowers C := fun h =>
    (by decide : ¬(A = 1 ∨ A = z ∨ A = C ∨ A = C⁻¹)) ((fourset oc A).mp (h ▸ mem_zpowers A))
  have bc : zpowers B ≠ zpowers C := fun h =>
    (by decide : ¬(B = 1 ∨ B = z ∨ B = C ∨ B = C⁻¹)) ((fourset oc B).mp (h ▸ mem_zpowers B))
  have ca := (Nat.card_zpowers A).trans oa
  have cb := (Nat.card_zpowers B).trans ob
  have cc := (Nat.card_zpowers C).trans oc
  have ct := (card_top (G := Q)).trans size
  have co : Nat.card (⊥ : Subgroup Q) = 1 := card_bot
  have cz := zcard
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,univ]
  repeat rw [Finset.card_insert_of_notMem]
  all_goals simp only [Finset.card_singleton,Finset.mem_insert,Finset.mem_singleton]
  all_goals grind

lemma four_le (H : Subgroup Q) (h : Nat.card H = 4) : Z < H ∧ H < ⊤ := by
  have ne : H ≠ ⊥ := fun e => by rw [e,card_bot] at h; contradiction
  have le : Z ≤ H := zpowers_le.mpr (zmem H ne)
  refine ⟨lt_of_le_of_ne le ?_,lt_of_le_of_ne le_top ?_⟩
  · intro e
    rw [← e,zcard] at h
    contradiction
  · intro e
    rw [e,card_top,size] at h
    contradiction

lemma meet_join (H K : Subgroup Q) (h : Nat.card H = 4) (k : Nat.card K = 4) (hne : H ≠ K) :
    ¬ H ≤ K ∧ ¬ K ≤ H ∧ H ⊓ K = Z ∧ H ⊔ K = ⊤ := by
  have hk : ¬ H ≤ K := fun e => hne (eq_of_le_of_card_ge e (by rw [h,k]))
  have kh : ¬ K ≤ H := fun e => hne (eq_of_le_of_card_ge e (by rw [h,k])).symm
  have hl := card_lt_of_lt (show H ⊓ K < H from inf_lt_left.mpr hk)
  have hu := card_lt_of_lt (show H < H ⊔ K from left_lt_sup.mpr kh)
  rw [h] at hl hu
  have le := le_inf (four_le H h).1.le (four_le K k).1.le
  refine ⟨hk,kh,(eq_of_le_of_card_ge le ?_).symm,(H ⊔ K).eq_top_of_le_card ?_⟩
  · rw [zcard]
    have := sizes (H ⊓ K)
    omega
  · rw [size]
    have := sizes (H ⊔ K)
    omega

theorem list_by_order :
    Nat.card (Subgroup Q) = 6 ∧
    (∀ H : Subgroup Q, H = ⊥ ∨ H = Z ∨ H = zpowers A ∨ H = zpowers B ∨ H = zpowers C ∨ H = ⊤) ∧
    (∀ x : Q, orderOf x = 2 ↔ x = z) ∧
    (∀ x : Q, x ∈ Z ↔ x = 1 ∨ x = z) ∧
    (∀ H : Subgroup Q, H ≠ ⊥ → z ∈ H) ∧ ⊥ < Z ∧
    (∀ x : Q, x = A ∨ x = B ∨ x = C → Nat.card (zpowers x) = 4 ∧
      (∀ y : Q, y ∈ zpowers x ↔ y = 1 ∨ y = z ∨ y = x ∨ y = x⁻¹)) ∧
    (∀ H : Subgroup Q, Nat.card H = 4 → Z < H ∧ H < ⊤) ∧
    (∀ H K : Subgroup Q, Nat.card H = 4 → Nat.card K = 4 → H ≠ K →
      ¬ H ≤ K ∧ ¬ K ≤ H ∧ H ⊓ K = Z ∧ H ⊔ K = ⊤) := by
  refine ⟨count,classify,only_two,zset,zmem,?_,?_,four_le,meet_join⟩
  · exact bot_lt_iff_ne_bot.mpr ((one_lt_card_iff_ne_bot Z).mp (by rw [zcard];decide))
  · intro x hx
    have ho : orderOf x = 4 := by rcases hx with rfl | rfl | rfl; exact oa; exact ob; exact oc
    exact ⟨(Nat.card_zpowers x).trans ho,fourset ho⟩

def Hamiltonian : Prop := (∀ H : Subgroup Q, H.Normal) ∧ ¬ IsMulCommutative Q ∧
  (∀ g x : Q, g*x*g⁻¹ = x ∨ g*x*g⁻¹ = x⁻¹)

lemma nonabelian : ¬ IsMulCommutative Q := by
  intro h
  exact (by decide : A * B ≠ B * A) (isMulCommutative_iff.mp h A B)

lemma zcentral : z ∈ center Q := by
  apply Subgroup.mem_center_iff.mpr
  rintro (i | i) <;> change Fin 4 at i <;> fin_cases i <;> decide

lemma normal_by_size (H : Subgroup Q) : H.Normal := by
  have h4 (K : Subgroup Q) (h : Nat.card K = 4) : K.Normal := by
    apply normal_of_index_eq_two
    have e := K.index_mul_card
    rw [size,h] at e
    omega
  rcases classify H with rfl | rfl | rfl | rfl | rfl | rfl
  · infer_instance
  · exact normal_of_le_center (zpowers_le.mpr zcentral)
  · exact h4 _ ((Nat.card_zpowers A).trans oa)
  · exact h4 _ ((Nat.card_zpowers B).trans ob)
  · exact h4 _ ((Nat.card_zpowers C).trans oc)
  · infer_instance

theorem index_two_or_central : Hamiltonian := by
  refine ⟨normal_by_size,nonabelian,?_⟩
  intro g x
  have mem := (normal_by_size (zpowers x)).conj_mem x (mem_zpowers x) g
  have ho : orderOf x = orderOf (g*x*g⁻¹) :=
    SemiconjBy.orderOf_eq g (show g*x = g*x*g⁻¹*g by group)
  by_cases hx : x = 1
  · simp [hx]
  by_cases hz : x = z
  · subst x
    exact Or.inl ((only_two _).mp (ho.symm.trans oz))
  have ox := (four hx hz).1
  rw [ox] at ho
  rcases (fourset ox _).mp mem with e | e | e | e
  · rw [e,orderOf_one] at ho
    contradiction
  · rw [e,oz] at ho
    contradiction
  · exact Or.inl e
  · exact Or.inr e

/-- Only the multiplication table and the square of a noncentral element are needed. -/
lemma commute_or_anti (g x : Q) : g*x = x*g ∨ g*x = z*x*g := by
  rcases g with i | i <;> rcases x with j | j <;> change Fin 4 at i j <;>
    fin_cases i <;> fin_cases j <;> decide

lemma conjugates (g x : Q) : g*x*g⁻¹ = x ∨ g*x*g⁻¹ = x⁻¹ := by
  by_cases hx : x = 1
  · simp [hx]
  by_cases hz : x = z
  · subst x
    rw [Subgroup.mem_center_iff.mp zcentral g,mul_inv_cancel_right]
    exact Or.inl rfl
  rcases commute_or_anti g x with h | h
  · exact Or.inl (by rw [h,mul_inv_cancel_right])
  · right
    rw [h,mul_inv_cancel_right,eq_inv_iff_mul_eq_one,mul_assoc,← pow_two,(four hx hz).2]
    decide

theorem element_or_inverse : Hamiltonian := by
  refine ⟨?_,nonabelian,conjugates⟩
  intro H
  constructor
  intro x hx g
  rcases conjugates g x with h | h
  · rw [h]; exact hx
  · rw [h]; exact H.inv_mem hx

end Arche.Lessons.Astra.ZooQuaternionGroup1.Lattice
