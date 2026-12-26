import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Index
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Classes
import Arche.Lessons.CertFour.LinIwasawa.SmallFields
open scoped MatrixGroups
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Sheet
open Special Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2

abbrev Z := Subgroup.center G
def fam (d : ℕ) := {H : Subgroup G | Nat.card H = d}

lemma center (x : G) : x ∈ Z ↔ x = 1 ∨ x = -1 :=
  Arche.Lessons.Linear.SylowOfSL2.memCentreIff x

lemma zcard : Nat.card Z = 2 := by
  change (Z : Set G).ncard = 2
  rw [show (Z : Set G) = {1,-1} from Set.ext center, Set.ncard_pair ne.symm]

lemma div (H : Subgroup G) {x : G} (hx : x ∈ H) : orderOf x ∣ Nat.card H := by
  simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨x,hx⟩ : H)

lemma even (H : Subgroup G) (h : 2 ∣ Nat.card H) : Z ≤ H := by
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 h
  have he := (orderTwoOdd (by decide : (2:F) ≠ 0) x.val).mp ((Subgroup.orderOf_coe x).trans hx)
  intro y hy
  rcases (center y).mp hy with rfl|rfl
  · exact H.one_mem
  · exact he ▸ x.property

lemma small (H : Subgroup G) (h : Nat.card H = 2) : H = Z :=
  (Subgroup.eq_of_le_of_card_ge (even H (by rw [h])) (by rw [h,zcard])).symm

lemma minusSix {x : G} (h : orderOf x = 3) : orderOf (-x) = 6 := by
  have hx : x ∈ (three : Set G) := by rw [← sets.2.2.1]; exact h
  have ht := powers.2.1 x hx
  exact tracePos (by simp [ht.1]) (by simpa using ht.2)

lemma threeIn (H : Subgroup G) (h : 3 ∣ Nat.card H) :
    ∃ x ∈ H, orderOf x = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 3 h
  exact ⟨x,x.property,(Subgroup.orderOf_coe x).trans hx⟩

lemma generator (H : Subgroup G) (h : Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6) :
    ∃ x ∈ H, orderOf x = Nat.card H := by
  rcases h with h|h|h
  · obtain ⟨x,hx,he⟩ := threeIn H (by rw [h])
    exact ⟨x,hx,he.trans h.symm⟩
  · have hn : ¬ H ≤ Z := by
      intro he
      have := Subgroup.card_dvd_of_le he
      rw [zcard,h] at this
      contradiction
    obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp hn
    have hd := div H hx
    rw [h] at hd
    change x ∉ Z at hnx
    rw [center] at hnx
    have := orderCases x
    refine ⟨x,hx,?_⟩
    rcases this with h1|h2|h4|h3|h6
    · exact (hnx (.inl h1.1)).elim
    · exact (hnx (.inr h2.1)).elim
    · exact h4.2.trans h.symm
    · rw [h3.2] at hd; contradiction
    · rw [h6.2] at hd; contradiction
  · obtain ⟨x,hx,he⟩ := threeIn H (by rw [h];decide)
    have hm : (-1:G) ∈ H := even H (by rw [h]; decide) ((center _).mpr (.inr rfl))
    exact ⟨-x,by simpa using H.mul_mem hm hx,(minusSix he).trans h.symm⟩

lemma cyclic (H : Subgroup G) (h : Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6) :
    IsCyclic H := by
  obtain ⟨x,hx,he⟩ := generator H h
  exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨⟨x,hx⟩,(Subgroup.orderOf_coe _).symm.trans he⟩

lemma twoGen (H : Subgroup G) (h : Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6) :
    Nat.card {x : H // orderOf x = Nat.card H} = 2 := by
  classical
  have := cyclic H h
  let := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card (α := H), Nat.card_eq_fintype_card, Fintype.card_subtype,
    IsCyclic.card_orderOf_eq_totient (dvd_refl _), ← Nat.card_eq_fintype_card]
  rcases h with h|h|h <;> rw [h] <;> decide

lemma genCount (d : ℕ) (h : d = 3 ∨ d = 4 ∨ d = 6) :
    (ByOrder d).ncard = (fam d).ncard * 2 := by
  classical
  let f : (ByOrder d) → (fam d) := fun x => ⟨Subgroup.zpowers x.val,
    (Nat.card_zpowers x.val).trans x.property⟩
  let := Fintype.ofFinite (fam d)
  change Nat.card (ByOrder d) = Nat.card (fam d) * 2
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have fibre (H : fam d) : Nat.card {x // f x = H} = 2 := by
    have hd : Nat.card H.val = d := H.property
    refine Eq.trans ?_ (twoGen H.val (by rw [hd];exact h))
    apply Nat.card_congr
    have mem (x : ByOrder d) : f x = H ↔ x.val ∈ H.val := by
      rw [← Subtype.val_inj]
      change Subgroup.zpowers x.val = H.val ↔ _
      exact ⟨fun he => he ▸ Subgroup.mem_zpowers x.val, fun hx =>
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx)
          (by rw [Nat.card_zpowers,hd,show orderOf x.val = d from x.property])⟩
    exact {
      toFun := fun x => ⟨⟨x.val.val,(mem x.val).mp x.property⟩,
        (Subgroup.orderOf_coe _).symm.trans ((show orderOf x.val.val = d from x.val.property).trans hd.symm)⟩
      invFun := fun x => ⟨⟨x.val.val,(Subgroup.orderOf_coe x.val).trans (x.property.trans hd)⟩,
        (mem _).mpr x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [fibre,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card]

lemma notNormal (H : Subgroup G) (h : Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6) :
    ¬ H.Normal := by
  intro hn
  obtain ⟨x,hx,he⟩ := generator H h
  have hs := Classes.classSize x (by rintro rfl;rw [orderOf_one] at he;omega) (by
    rintro rfl;rw [(orderTwoOdd (by decide : (2:F) ≠ 0) _).mpr rfl] at he;omega)
  have hin (y : conjugatesOf x) : y.val ∈ H ∧ orderOf y.val = Nat.card H := by
    rcases y with ⟨y,hy⟩
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    exact ⟨Subgroup.Normal.conj_mem _ hx _,((MulAut.conj g).orderOf_eq x).trans he⟩
  let f : (conjugatesOf x) → {y : H // orderOf y = Nat.card H} :=
    fun y => ⟨⟨y.val,(hin y).1⟩,(Subgroup.orderOf_coe _).symm.trans (hin y).2⟩
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext (congrArg (fun z => z.val.val) eq)
  have hl := Nat.card_le_card_of_injective f hi
  rw [twoGen H h,Nat.card_coe_set_eq,hs] at hl
  split at hl <;> omega

def shape3 (x : G) : Finset G := {1,x,x⁻¹}
def shape4 (x : G) : Finset G := {1,-1,x,-x}
def shape6 (x : G) : Finset G := {1,-1,x,-x,x⁻¹,-x⁻¹}

lemma types (H : Subgroup G) :
    (Nat.card H = 3 → ∃ x : G, orderOf x = 3 ∧ (H : Set G) = ↑(shape3 x)) ∧
    (Nat.card H = 4 → ∃ x ∈ ({a,b,c} : Finset G), (H : Set G) = ↑(shape4 x)) ∧
    (Nat.card H = 6 → ∃ x : G, orderOf x = 3 ∧ (H : Set G) = ↑(shape6 x)) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · obtain ⟨x,hx,ho⟩ := threeIn H (by rw [h])
    have h3 : x ∈ (three : Set G) := by rw [← sets.2.2.1];exact ho
    refine ⟨x,ho,(Set.eq_of_subset_of_ncard_le ?_ ?_).symm⟩
    · simp [shape3,Set.insert_subset_iff,hx]
    · rw [Set.ncard_coe_finset,(by decide : ∀ x ∈ three, (shape3 x).card = 3) x h3]
      exact h.le
  · obtain ⟨x,hx,ho⟩ := generator H (.inr (.inl h))
    have hf : x ∈ (four : Set G) := by rw [← sets.2.2.2.1];exact ho.trans h
    have hm : (-1:G) ∈ H := even H (by rw [h]; decide) ((center _).mpr (.inr rfl))
    obtain ⟨y,hy,he⟩ := (by decide : ∀ x ∈ four, ∃ y ∈ ({a,b,c} : Finset G), shape4 x = shape4 y) x hf
    refine ⟨y,hy,?_⟩
    rw [← he]
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · have hh : -x ∈ H := by simpa using H.mul_mem hm hx
      simp [shape4,Set.insert_subset_iff,hx,hm,hh]
    · rw [Set.ncard_coe_finset,(by decide : ∀ x ∈ four, (shape4 x).card = 4) x hf]
      exact h.le
  · obtain ⟨x,hx,ho⟩ := threeIn H (by rw [h];decide)
    have h3 : x ∈ (three : Set G) := by rw [← sets.2.2.1];exact ho
    have hm : (-1:G) ∈ H := even H (by rw [h]; decide) ((center _).mpr (.inr rfl))
    refine ⟨x,ho,(Set.eq_of_subset_of_ncard_le ?_ ?_).symm⟩
    · have hh : -x ∈ H := by simpa using H.mul_mem hm hx
      have hi : -x⁻¹ ∈ H := by simpa using H.mul_mem hm (H.inv_mem hx)
      simp [shape6,Set.insert_subset_iff,hx,hm,hh,hi]
    · rw [Set.ncard_coe_finset,(by decide : ∀ x ∈ three, (shape6 x).card = 6) x h3]
      exact h.le

lemma makeQ : ∃ Q : Subgroup G, (Q : Set G) = signed a b ∧ Nat.card Q = 8 ∧
    Nonempty (Q ≃* QuaternionGroup 2) := by
  have hw : a*a = -1 := by decide
  have hb : b*b = -1 := by decide
  have t : b*a = -(a*b) := by decide
  have h2 : (2:F) ≠ 0 := by decide
  have ht := table a b hw hb t
  obtain ⟨Q,hQ⟩ := subgroup a b ht.2.2.2.2.2.2.2
  have hc := (eightElements h2 a b hw hb t ht.1 Q hQ).1
  obtain ⟨e,_⟩ := (quaternion h2 a b hw hb t Q hQ hc).2.2.2.2
  exact ⟨Q,hQ,hc,⟨e⟩⟩

variable {Q : Subgroup G}

lemma onlyEight (hQ : (Q : Set G) = signed a b) (hc : Nat.card Q = 8)
    (H : Subgroup G) (h : Nat.card H = 8) : H = Q := by
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [h,hc])
  intro x hx
  have hd := div H hx
  rw [h] at hd
  change x ∈ (Q : Set G)
  rw [hQ, signed, show a*b = c by decide]
  rcases orderCases x with h1|h2|h4|h3|h6
  · simp [h1.1]
  · simp [h2.1]
  · have hf : x ∈ (four : Set G) := by rw [← sets.2.2.2.1]; exact h4.2
    simp [four] at hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · rw [h3.2] at hd; contradiction
  · rw [h6.2] at hd; contradiction

lemma possible (H : Subgroup G) :
    Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
    Nat.card H = 6 ∨ Nat.card H = 8 ∨ Nat.card H = 24 := by
  have hd := H.card_subgroup_dvd_card
  rw [card] at hd
  have hm := Nat.le_of_dvd (by decide : 0 < 24) hd
  have ht := Index.no_twelve H
  generalize Nat.card H = d at *
  interval_cases d <;> first | decide | contradiction

lemma normals (hQ : (Q : Set G) = signed a b) (hc : Nat.card Q = 8) (H : Subgroup G) :
    H.Normal ↔ H = ⊥ ∨ H = Z ∨ H = Q ∨ H = ⊤ := by
  constructor
  · intro hn
    rcases possible H with h|h|h|h|h|h|h
    · exact .inl (Subgroup.card_eq_one.mp h)
    · exact .inr (.inl (small H h))
    · exact (notNormal H (.inl h) hn).elim
    · exact (notNormal H (.inr (.inl h)) hn).elim
    · exact (notNormal H (.inr (.inr h)) hn).elim
    · exact .inr (.inr (.inl (onlyEight hQ hc H h)))
    · exact .inr (.inr (.inr (H.eq_top_of_card_eq (h.trans card.symm))))
  · rintro (h|h|h|h) <;> rw [h] <;> try infer_instance
    constructor
    intro x hx g
    have he := onlyEight hQ hc (Q.map (MulAut.conj g).toMonoidHom)
      ((Subgroup.card_map_of_injective (K := Q) (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).trans hc)
    exact he ▸ (show g*x*g⁻¹ ∈ Q.map (MulAut.conj g).toMonoidHom from ⟨x,hx,rfl⟩)

lemma normalCount (hQ : (Q : Set G) = signed a b) (hc : Nat.card Q = 8) :
    {H : Subgroup G | H.Normal}.ncard = 4 := by
  have he : {H : Subgroup G | H.Normal} = {⊥, Z, Q, ⊤} := Set.ext (normals hQ hc)
  have n (H K : Subgroup G) (h : Nat.card H ≠ Nat.card K) : H ≠ K := fun e => h (by rw [e])
  have b : (⊥ : Subgroup G) ∉ ({Z,Q,⊤} : Set (Subgroup G)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨n _ _ (by rw [Subgroup.card_bot,zcard];decide),n _ _ (by rw [Subgroup.card_bot,hc];decide),
      n _ _ (by rw [Subgroup.card_bot,Subgroup.card_top,card];decide)⟩
  have z : Z ∉ ({Q,⊤} : Set (Subgroup G)) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨n _ _ (by rw [zcard,hc];decide),n _ _ (by rw [zcard,Subgroup.card_top,card];decide)⟩
  have q : Q ≠ ⊤ := n _ _ (by rw [hc,Subgroup.card_top,card];decide)
  rw [he,Set.ncard_insert_of_notMem b,Set.ncard_insert_of_notMem z,Set.ncard_pair q]

lemma nonCounts : (fam 3).ncard = 4 ∧ (fam 4).ncard = 3 ∧ (fam 6).ncard = 4 := by
  have ht := genCount 3 (by decide)
  have hf := genCount 4 (by decide)
  have hs := genCount 6 (by decide)
  obtain ⟨_,_,h3,h4,h6⟩ := orderCounts
  omega

lemma total (hQ : (Q : Set G) = signed a b) (hc : Nat.card Q = 8) :
    Nat.card (Subgroup G) = 15 := by
  let s := {H : Subgroup G | H.Normal}
  have he : (Set.univ : Set (Subgroup G)) = s ∪ (fam 3 ∪ (fam 4 ∪ fam 6)) := by
    ext H
    refine iff_of_true trivial ?_
    rcases possible H with h|h|h|h|h|h|h
    · exact Or.inl ((normals hQ hc _).mpr (.inl (Subgroup.card_eq_one.mp h)))
    · exact Or.inl ((normals hQ hc _).mpr (.inr (.inl (small H h))))
    · exact Or.inr (.inl h)
    · exact Or.inr (.inr (.inl h))
    · exact Or.inr (.inr (.inr h))
    · exact Or.inl ((normals hQ hc _).mpr (.inr (.inr (.inl (onlyEight hQ hc H h)))))
    · exact Or.inl ((normals hQ hc _).mpr (.inr (.inr (.inr (H.eq_top_of_card_eq (h.trans card.symm))))))
  have hd : Disjoint s (fam 3 ∪ (fam 4 ∪ fam 6)) := Set.disjoint_left.mpr fun H hn h => notNormal H h hn
  have h3 : Disjoint (fam 3) (fam 4 ∪ fam 6) := by
    apply Set.disjoint_left.mpr
    intro H hh ht
    change Nat.card H = 3 at hh
    change Nat.card H = 4 ∨ Nat.card H = 6 at ht
    omega
  have h4 : Disjoint (fam 4) (fam 6) := Set.disjoint_left.mpr fun H hh ht =>
    (by decide : 4 ≠ 6) ((show Nat.card H = 4 from hh).symm.trans ht)
  rw [← Set.ncard_univ, he,Set.ncard_union_eq hd,Set.ncard_union_eq h3,Set.ncard_union_eq h4,
    normalCount hQ hc,nonCounts.1,nonCounts.2.1,nonCounts.2.2]

lemma alt : Nonempty ((G ⧸ Z) ≃* alternatingGroup (Fin 4)) :=
  (Arche.Lessons.CertFour.LinIwasawa.SmallFields.three (F := F)
    (by rw [Nat.card_eq_fintype_card];decide)).2.2.2

lemma notInside : ¬ commutator G ≤ Z := by
  obtain ⟨e⟩ := alt
  intro h
  let f := e.toMonoidHom.comp (QuotientGroup.mk' Z)
  have hs : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective Z)
  have hk : commutator G ≤ f.ker := by
    intro x hx
    change e (QuotientGroup.mk' Z x) = 1
    rw [show QuotientGroup.mk' Z x = 1 from (QuotientGroup.eq_one_iff _).mpr (h hx), map_one]
  have hb : commutator (alternatingGroup (Fin 4)) = ⊥ := by
    rw [← map_commutator_of_surjective hs]
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mp (hk hx)
  have hh := alternatingGroup.kleinFour_card_of_card_eq_four (Nat.card_fin 4)
  rw [alternatingGroup.kleinFour_eq_commutator (Nat.card_fin 4),hb,Subgroup.card_bot] at hh
  contradiction

lemma derived (hQ : (Q : Set G) = signed a b) (hc : Nat.card Q = 8) [Q.Normal] :
    Nat.card (G ⧸ Q) = 3 ∧ IsCyclic (G ⧸ Q) ∧ commutator G = Q := by
  have h := Q.card_eq_card_quotient_mul_card_subgroup
  rw [card,hc] at h
  have h3 : Nat.card (G ⧸ Q) = 3 := by omega
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hh := isCyclic_of_prime_card h3
  refine ⟨h3,hh,?_⟩
  have hle : commutator G ≤ Q :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (by infer_instance)
  rcases (normals hQ hc _).mp (inferInstance : (commutator G).Normal) with hb|hz|he|ht
  · exact (notInside (hb ▸ bot_le)).elim
  · exact (notInside hz.le).elim
  · exact he
  · rw [ht] at hle
    rw [top_unique hle,Subgroup.card_top,card] at hc
    contradiction

theorem sheet :
    Nat.card G = 24 ∧ c = a*b ∧
    (tr 0 = ↑four ∧ tr (-1) = insert 1 (three : Set G) ∧ tr 1 = insert (-1) (six : Set G)) ∧
    ((tr 0).ncard = 6 ∧ (tr (-1)).ncard = 9 ∧ (tr 1).ncard = 9) ∧
    (ByOrder 1 = {1} ∧ ByOrder 2 = {-1} ∧ ByOrder 3 = ↑three ∧
      ByOrder 4 = ↑four ∧ ByOrder 6 = ↑six) ∧
    ((ByOrder 1).ncard = 1 ∧ (ByOrder 2).ncard = 1 ∧ (ByOrder 3).ncard = 8 ∧
      (ByOrder 4).ncard = 6 ∧ (ByOrder 6).ncard = 8) ∧
    Classes.Data ∧ (∀ x : G, x ∈ Subgroup.center G ↔ x = 1 ∨ x = -1) ∧
    Nonempty ((G ⧸ Z) ≃* alternatingGroup (Fin 4)) ∧
    Nat.card (Subgroup G) = 15 ∧ {H : Subgroup G | H.Normal}.ncard = 4 ∧
    ((fam 3).ncard = 4 ∧ (fam 4).ncard = 3 ∧ (fam 6).ncard = 4) ∧
    (∀ H : Subgroup G, Nat.card H ≠ 12) ∧
    (∀ H : Subgroup G,
      (Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6 → IsCyclic H) ∧
      (Nat.card H = 3 → ∃ x : G, orderOf x = 3 ∧ (H : Set G) = ↑(shape3 x)) ∧
      (Nat.card H = 4 → ∃ x ∈ ({a,b,c} : Finset G), (H : Set G) = ↑(shape4 x)) ∧
      (Nat.card H = 6 → ∃ x : G, orderOf x = 3 ∧ (H : Set G) = ↑(shape6 x))) ∧
    ∃ Q : Subgroup G, ∃ _ : Q.Normal,
      (Q : Set G) = signed a b ∧ Nat.card Q = 8 ∧ Nonempty (Q ≃* QuaternionGroup 2) ∧
      (∀ H : Subgroup G, Nat.card H = 8 → H = Q) ∧
      (∀ H : Subgroup G, H.Normal ↔ H = ⊥ ∨ H = Z ∨ H = Q ∨ H = ⊤) ∧
      Nat.card (G ⧸ Q) = 3 ∧ IsCyclic (G ⧸ Q) ∧ commutator G = Q := by
  obtain ⟨Q,hQ,hc,hiso⟩ := makeQ
  have hn := (normals hQ hc Q).mpr (.inr (.inr (.inl rfl)))
  exact ⟨card,by decide,traces,counts,sets,orderCounts,Classes.data,center,alt,total hQ hc,
    normalCount hQ hc,nonCounts,Index.no_twelve,fun H => ⟨cyclic H,types H⟩,Q,hn,hQ,hc,hiso,
    onlyEight hQ hc,normals hQ hc,derived hQ hc⟩

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Sheet
