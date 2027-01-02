import Mathlib

namespace Arche.Lessons.Astra.AbelianGenerators1.Exponents

open Subgroup

noncomputable section

variable {G : Type*} [CommGroup G]

/-- All possible last exponents, without selecting a normal form. -/
def exps (K H : Subgroup G) (x : G) : AddSubgroup ℤ where
  carrier := {j | ∃ a ∈ K, a*x^j ∈ H}
  zero_mem' := ⟨1,K.one_mem,by simp⟩
  add_mem' := by
    rintro i j ⟨a,ha,hi⟩ ⟨b,hb,hj⟩
    exact ⟨a*b,K.mul_mem ha hb,by rw [zpow_add,mul_mul_mul_comm]; exact H.mul_mem hi hj⟩
  neg_mem' := by
    rintro i ⟨a,ha,hi⟩
    exact ⟨a⁻¹,K.inv_mem ha,by rw [zpow_neg,← mul_inv]; exact H.inv_mem hi⟩

lemma least (E : AddSubgroup ℤ) :
    ∃ d : ℕ, (d : ℤ) ∈ E ∧ ∀ j ∈ E, (d : ℤ) ∣ j := by
  classical
  by_cases h : ∃ n : ℕ, (n : ℤ) ∈ E ∧ 0 < n
  · let d := Nat.find h
    obtain ⟨hd,hp⟩ := Nat.find_spec h
    have dp : 0 < (d : ℤ) := by exact_mod_cast hp
    refine ⟨d,hd,fun j hj => Int.dvd_of_emod_eq_zero ?_⟩
    have hr : j % (d : ℤ) ∈ E := by
      rw [Int.emod_def,mul_comm]
      exact E.sub_mem hj (E.zsmul_mem hd _)
    have h0 := Int.emod_nonneg j dp.ne'
    have h1 := Int.emod_lt_of_pos j dp
    by_contra hn
    have lt : d ≤ (j % (d : ℤ)).toNat :=
      Nat.find_min' h ⟨by simpa [Int.toNat_of_nonneg h0] using hr,by omega⟩
    omega
  · refine ⟨0,by simp,fun j hj => ?_⟩
    suffices j = 0 by simp [this]
    by_contra he
    apply h
    refine ⟨j.natAbs,?_,Int.natAbs_pos.mpr he⟩
    rw [Int.natCast_natAbs,abs_eq_max_neg]
    rcases le_total j (-j) with hl|hl
    · rw [max_eq_right hl]; exact E.neg_mem hj
    · rw [max_eq_left hl]; exact hj

lemma correct (K H : Subgroup G) (x : G) (sub : H ≤ K ⊔ zpowers x) :
    ∃ w ∈ H, H = (H ⊓ K) ⊔ zpowers w := by
  obtain ⟨d,⟨a,ha,hw⟩,div⟩ := least (exps K H x)
  let w := a*x^(d : ℤ)
  refine ⟨w,hw,le_antisymm ?_ (sup_le inf_le_left (zpowers_le.mpr hw))⟩
  intro g hg
  obtain ⟨b,hb,z,hz,rfl⟩ := mem_sup.mp (sub hg)
  obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp hz
  obtain ⟨q,rfl⟩ := div j ⟨b,hb,hg⟩
  have residual : (b*x^((d:ℤ)*q)) * (w^q)⁻¹ ∈ K := by
    unfold w
    rw [mul_zpow,← zpow_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    exact K.mul_mem hb (K.inv_mem (K.zpow_mem ha q))
  exact mem_sup.mpr ⟨_,⟨H.mul_mem hg (H.inv_mem (H.zpow_mem hw q)),residual⟩,
    w^q,zpow_mem (mem_zpowers _) _,inv_mul_cancel_right _ _⟩

lemma last {n : ℕ} (x : Fin (n+1) → G) :
    closure (Set.range x) =
      closure (Set.range (fun i : Fin n => x i.castSucc)) ⊔ zpowers (x (Fin.last n)) := by
  rw [zpowers_eq_closure,← Subgroup.closure_union]
  congr 1
  ext g
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases (.inr rfl) (fun j => .inl ⟨j,rfl⟩) i
  · rintro (⟨i,rfl⟩|rfl)
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

def Triangular {n : ℕ} (x y : Fin n → G) :=
  ∀ i, y i ∈ closure (x '' Set.Iic i)

theorem triangular (n : ℕ) (x : Fin n → G) (H : Subgroup G)
    (sub : H ≤ closure (Set.range x)) :
    ∃ y : Fin n → G, closure (Set.range y) = H ∧ Triangular x y := by
  induction n generalizing H with
  | zero =>
    have eq : H = ⊥ := by simpa using sub
    exact ⟨x,by simp [eq],fun i => i.elim0⟩
  | succ n ih =>
    let z (i : Fin n) := x i.castSucc
    let K := closure (Set.range z)
    obtain ⟨w,hw,eq⟩ := correct K H (x (Fin.last n)) (by rw [last] at sub; exact sub)
    obtain ⟨v,hv,tri⟩ := ih z (H ⊓ K) inf_le_right
    let y := Fin.snoc (α := fun _ => G) v w
    have yl : y (Fin.last n) = w := Fin.snoc_last (α := fun _ => G) _ _
    have yc (j : Fin n) : y j.castSucc = v j := Fin.snoc_castSucc (α := fun _ => G) _ _ _
    refine ⟨y,?_,fun i => ?_⟩
    · rw [last,yl,show (fun j : Fin n => y j.castSucc) = v from funext yc,hv,← eq]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [yl,show Set.Iic (Fin.last n) = Set.univ from
          Set.eq_univ_of_forall (fun k => Fin.le_last k),Set.image_univ]
        exact sub hw
      · rw [yc]
        refine closure_mono ?_ (tri j)
        rintro _ ⟨k,hk,rfl⟩
        exact ⟨k.castSucc,Fin.castSucc_le_castSucc_iff.mpr hk,rfl⟩

theorem generated {n : ℕ} (x : Fin n → G) (hx : closure (Set.range x) = ⊤)
    (H : Subgroup G) : ∃ y : Fin n → G, closure (Set.range y) = H ∧ Triangular x y :=
  triangular n x H (by rw [hx]; exact le_top)

lemma cyclic (x : G) (hx : zpowers x = ⊤) (H : Subgroup G) : ∃ y : G, H = zpowers y := by
  obtain ⟨y,_,eq⟩ := correct ⊥ H x (by simp [hx])
  exact ⟨y,by simpa using eq⟩

lemma rank [Group.FG G] (H : Subgroup G) : ∃ _inst : Group.FG H, Group.rank H ≤ Group.rank G := by
  obtain ⟨S,hs,gen⟩ := Group.rank_spec G
  let e := (Finset.equivFinOfCardEq hs).symm
  let x (i : Fin (Group.rank G)) := (e i).val
  have ran : Set.range x = (S : Set G) := by
    ext g
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hg
      exact ⟨e.symm ⟨g,hg⟩,congrArg Subtype.val (e.apply_symm_apply ⟨g,hg⟩)⟩
  obtain ⟨y,hy,_⟩ := generated x (by rw [ran,gen]) H
  subst H
  refine ⟨inferInstance,(Subgroup.rank_closure_finite_le_nat_card _).trans ?_⟩
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization y)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

theorem certificate (G : Type*) [CommGroup G] :
    (∀ (n : ℕ) (x : Fin n → G), closure (Set.range x) = ⊤ →
      ∀ H : Subgroup G, ∃ y : Fin n → G, closure (Set.range y) = H ∧ Triangular x y) ∧
    (∀ [Group.FG G] (H : Subgroup G), ∃ _inst : Group.FG H, Group.rank H ≤ Group.rank G) ∧
    (∀ x : G, zpowers x = ⊤ → ∀ H : Subgroup G, ∃ y : G, H = zpowers y) :=
  ⟨fun _ => generated,@rank G _,cyclic⟩


end
end Arche.Lessons.Astra.AbelianGenerators1.Exponents
