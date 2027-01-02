import Arche.Lessons.GroupProofs.ProductsDirect1.CancellationCounts
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
import Arche.Lessons.GroupSeries.RemakCentralAutomorphisms

namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Cancel
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
open Arche.Lessons.Astra.SeriesIndecomposableGroups1
open Subgroup
noncomputable section
universe u
variable {G H K : Type u} [Group G] [Group H] [Group K]
abbrev CC (G : Type u) [Group G] := MaxOn G Normal ∧ MinOn G Normal
open Arche.Lessons.Products.ProductHomomorphisms
open Arche.Lessons.GroupProofs.ProductsDirect1.CancellationCounts

theorem homs [Finite G] [Finite H] [Finite K] :
    (Nonempty (G × H ≃* G × K) → Nonempty (H ≃* K)) ∧
    ∀ n : ℕ, 1 ≤ n → Nonempty ((Fin n → G) ≃* (Fin n → H)) → Nonempty (G ≃* H) := by
  constructor
  · rintro ⟨e⟩
    refine iso_of_counts fun T _ _ => ?_
    have he := Nat.card_congr (homsByTargetIso (L := T) e)
    rw [homCountOfTwoFactors, homCountOfTwoFactors] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos_iff.mpr ⟨⟨1⟩,FunLike.finite _⟩) he
  · rintro n hn ⟨e⟩
    refine iso_of_counts fun T _ _ => ?_
    have he := Nat.card_congr (homsByTargetIso (L := T) e)
    rw [homCountOfDirectPower, homCountOfDirectPower] at he
    exact Nat.pow_left_injective (Nat.ne_of_gt hn) he

abbrev Kind := ∀ (T : Type u), Group T → Prop
def kind (X : Type u) [Group X] : Kind.{u} := fun T _ => Nonempty (X ≃* T)
lemma same (e : G ≃* H) : kind G = kind H := by
  funext T t
  exact propext ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

variable {ι κ : Type} {A : ι → Subgroup G} {B : κ → Subgroup H}
def count (A : ι → Subgroup G) (T : Kind.{u}) := Nat.card {i // kind (A i) = T}

lemma pick (g : CC G) : ∃ n : ℕ, ∃ L : Fin n → Subgroup G, IsRemak L := by
  obtain ⟨I,_,L,a,b,c,d⟩ := Chain.maxGood g.1
  let _ := Fintype.ofFinite I
  exact ⟨_,_,(show IsRemak L from ⟨a,b,c,d⟩).comp (Fintype.equivFin I).symm⟩

lemma compare [Fintype ι] [Fintype κ] (h : CC H) (a : IsRemak A) (b : IsRemak B)
    (e : G ≃* H) : count A = count B := by
  let M := fun i => (A i).map e.toMonoidHom
  have hm : IsRemak M := {
    normal := fun i => (a.normal i).map _ e.surjective
    indecomposable := fun i => indecomposable_of_equiv
      ((A i).equivMapOfInjective e.toMonoidHom e.injective) (a.indecomposable i)
    independent := a.independent.map_orderIso e.mapSubgroup
    generate := by unfold M; rw [← Subgroup.map_iSup,a.generate,map_top_of_surjective _ e.surjective] }
  let u := Fintype.equivFin ι
  let v := Fintype.equivFin κ
  obtain ⟨s,hs⟩ := exchange h.1 h.2 (hm.comp u.symm) (b.comp v.symm)
  obtain ⟨θ,_,_,_,ht⟩ := exists_theta (hm.comp u.symm) ((b.comp v.symm).comp s) hs
  funext T
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (u.trans (s.trans v.symm)) fun i => ?_
  have ht' : (M i).map θ.toMonoidHom = B (v.symm (s (u i))) := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using ht (u i)
  have hkind := same (((A i).equivMapOfInjective e.toMonoidHom e.injective).trans
    (((M i).equivMapOfInjective θ.toMonoidHom θ.injective).trans (MulEquiv.subgroupCongr ht')))
  exact iff_of_eq (congrArg (· = T) hkind)


private lemma sandwich {A B : Subgroup (G × H)} (h : A ≤ B)
    (hl : A.comap (MonoidHom.inl G H) = B.comap (MonoidHom.inl G H))
    (hr : A.map (MonoidHom.snd G H) = B.map (MonoidHom.snd G H)) : A = B := by
  refine le_antisymm h ?_
  rintro ⟨g,y⟩ hgy
  have hy : y ∈ A.map (MonoidHom.snd G H) := by rw [hr]; exact ⟨(g,y),hgy,rfl⟩
  obtain ⟨⟨x,z⟩,hx,e⟩ := hy
  change z = y at e
  subst z
  have hm : (g*x⁻¹, (1:H)) ∈ B := by simpa using B.mul_mem hgy (B.inv_mem (h hx))
  have ha : g*x⁻¹ ∈ A.comap (MonoidHom.inl G H) := by rw [hl]; exact hm
  change (g*x⁻¹, (1:H)) ∈ A at ha
  simpa using A.mul_mem ha hx

lemma product (g : CC G) (h : CC H) : CC (G × H) := by
  have sur : Function.Surjective (MonoidHom.snd G H) := fun y => ⟨(1,y),rfl⟩
  constructor
  · intro C n m
    obtain ⟨r,a⟩ := g.1 (fun i => (C i).comap (MonoidHom.inl G H))
      (fun i => (n i).comap _) (fun _ _ hij => comap_mono (m hij))
    obtain ⟨s,b⟩ := h.1 (fun i => (C i).map (MonoidHom.snd G H))
      (fun i => (n i).map _ sur) (fun _ _ hij => map_mono (m hij))
    refine ⟨max r s,fun i hi => ?_⟩
    symm
    apply sandwich (m hi)
    · exact ((a _ ((le_max_left _ _).trans hi)).trans (a _ (le_max_left _ _)).symm).symm
    · exact ((b _ ((le_max_right _ _).trans hi)).trans (b _ (le_max_right _ _)).symm).symm
  · intro C n m
    obtain ⟨r,a⟩ := g.2 (fun i => (C i).comap (MonoidHom.inl G H))
      (fun i => (n i).comap _) (fun _ _ hij => comap_mono (m hij))
    obtain ⟨s,b⟩ := h.2 (fun i => (C i).map (MonoidHom.snd G H))
      (fun i => (n i).map _ sur) (fun _ _ hij => map_mono (m hij))
    refine ⟨max r s,fun i hi => ?_⟩
    apply sandwich (m hi)
    · exact (a _ ((le_max_left _ _).trans hi)).trans (a _ (le_max_left _ _)).symm
    · exact (b _ ((le_max_right _ _).trans hi)).trans (b _ (le_max_right _ _)).symm

lemma quotient (h : CC G) (f : G →* H) (hf : Function.Surjective f) : CC H := by
  constructor
  · intro C n m
    obtain ⟨r,hr⟩ := h.1 (fun i => (C i).comap f) (fun i => (n i).comap f)
      (fun _ _ hij => comap_mono (m hij))
    exact ⟨r,fun i hi => comap_injective hf (hr i hi)⟩
  · intro C n m
    obtain ⟨r,hr⟩ := h.2 (fun i => (C i).comap f) (fun i => (n i).comap f)
      (fun _ _ hij => comap_mono (m hij))
    exact ⟨r,fun i hi => comap_injective hf (hr i hi)⟩

private def extIso {r : ℕ} {L : Fin r → Subgroup G} (a : IsRemak L) :
    G ≃* ∀ i, L i := by
  let f : G →* ∀ i, L i := MonoidHom.pi (fun i => (pr L i).codRestrict (L i) (a.pr_mem i))
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    rw [← a.prod_components x, ← a.prod_components y]
    exact congrArg (fun w => (List.ofFn w).prod) (funext fun i =>
      congrArg Subtype.val (congrFun h i))
  · intro v
    refine ⟨(List.ofFn fun j => (v j : G)).prod,funext fun i => Subtype.ext ?_⟩
    change pr L i _ = (v i : G)
    rw [map_list_prod,List.map_ofFn]
    exact (prod_ofFn_eq i _ fun j hj => a.pr_other hj (v j).2).trans (a.pr_self (v i).2)

lemma recover {r s : ℕ} {L : Fin r → Subgroup G} {M : Fin s → Subgroup H}
    (a : IsRemak L) (b : IsRemak M) (eq : count L = count M) : Nonempty (G ≃* H) := by
  let f := fun i => kind (L i)
  let g := fun j => kind (M j)
  let e : ∀ T, {i // f i = T} ≃ {j // g j = T} :=
    fun T => (Finite.card_eq.mp (congrFun eq T)).some
  let σ := Equiv.ofFiberEquiv e
  have hiso (i) : Nonempty (L i ≃* M (σ i)) := by
    have hk : kind (M (σ i)) = kind (L i) := Equiv.ofFiberEquiv_map e i
    change kind (L i) (M (σ i)) _
    rw [← hk]
    exact ⟨MulEquiv.refl _⟩
  let shift : (∀ j, M j) ≃* ∀ i, M (σ i) :=
    { (Equiv.piCongrLeft (fun j => ↥(M j)) σ).symm with map_mul' := fun _ _ => rfl }
  exact ⟨(extIso a).trans ((MulEquiv.piCongrRight fun i => (hiso i).some).trans
    (shift.symm.trans (extIso b).symm))⟩

def together (A : ι → Subgroup G) (B : κ → Subgroup H) : ι ⊕ κ → Subgroup (G × H) :=
  Sum.elim (fun i => (A i).prod ⊥) (fun j => (⊥ : Subgroup G).prod (B j))

private def left (A : Subgroup G) (H : Type u) [Group H] :
    A ≃* A.prod (⊥ : Subgroup H) where
  toFun x := ⟨(x,1), x.2,one_mem _⟩
  invFun y := ⟨y.1.1,y.2.1⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext rfl (mem_bot.mp y.2.2).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

private def right (G : Type u) [Group G] (B : Subgroup H) :
    B ≃* (⊥ : Subgroup G).prod B where
  toFun x := ⟨(1,x), one_mem _,x.2⟩
  invFun y := ⟨y.1.2,y.2.2⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext (mem_bot.mp y.2.1).symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm rfl)

lemma add (a : IsRemak A) (b : IsRemak B) : IsRemak (together A B) := by
  constructor
  · rintro (i|j)
    · have := a.normal i
      exact prod_normal (A i) ⊥
    · have := b.normal j
      exact prod_normal ⊥ (B j)
  · rintro (i|j)
    · exact indecomposable_of_equiv (left (A i) H) (a.indecomposable i)
    · exact indecomposable_of_equiv (right G (B j)) (b.indecomposable j)
  · rintro (i|j)
    · have sub : others (together A B) (.inl i) ≤ (others A i).prod ⊤ := by
        refine iSup_le fun k => iSup_le fun ne => ?_
        cases k with
        | inl l => exact prod_mono (le_others (fun e => ne (congrArg Sum.inl e))) le_top
        | inr l => exact prod_mono bot_le le_top
      exact Subgroup.disjoint_def.mpr fun hx hy =>
        Prod.ext (Subgroup.disjoint_def.mp (a.independent i) hx.1 (sub hy).1) (mem_bot.mp hx.2)
    · have sub : others (together A B) (.inr j) ≤ (⊤ : Subgroup G).prod (others B j) := by
        refine iSup_le fun k => iSup_le fun ne => ?_
        cases k with
        | inl l => exact prod_mono le_top bot_le
        | inr l => exact prod_mono le_top (le_others (fun e => ne (congrArg Sum.inr e)))
      exact Subgroup.disjoint_def.mpr fun hx hy =>
        Prod.ext (mem_bot.mp hx.1) (Subgroup.disjoint_def.mp (b.independent j) hx.2 (sub hy).2)
  · apply top_unique
    rw [← Subgroup.top_prod_top, ← a.generate, ← b.generate, prod_le_iff,
      Subgroup.map_iSup,Subgroup.map_iSup]
    constructor
    · refine iSup_le fun i => le_trans ?_ (le_iSup (together A B) (.inl i))
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨hx,one_mem _⟩
    · refine iSup_le fun j => le_trans ?_ (le_iSup (together A B) (.inr j))
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨one_mem _,hx⟩

lemma count_sum [Finite ι] [Finite κ] (A : ι → Subgroup G) (B : κ → Subgroup H) (T : Kind.{u}) :
    count (together A B) T = count A T + count B T := by
  unfold count
  rw [Nat.card_congr Equiv.subtypeSum,Nat.card_sum]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      iff_of_eq (congrArg (· = T) (same (left (A i) H)).symm))
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      iff_of_eq (congrArg (· = T) (same (right G (B i))).symm))

def mult (g : CC G) := count (pick g).choose_spec.choose
lemma mult_eq [Fintype ι] (g : CC G) (a : IsRemak A) : mult g = count A :=
  compare g (pick g).choose_spec.choose_spec a (MulEquiv.refl G)
lemma iso (g : CC G) (h : CC H) (e : G ≃* H) : mult g = mult h :=
  compare h (pick g).choose_spec.choose_spec (pick h).choose_spec.choose_spec e
lemma complete (g : CC G) (h : CC H) (e : mult g = mult h) : Nonempty (G ≃* H) :=
  recover (pick g).choose_spec.choose_spec (pick h).choose_spec.choose_spec e
lemma plus (g : CC G) (h : CC H) (T : Kind.{u}) :
    mult (product g h) T = mult g T + mult h T := by
  rw [mult_eq _ (add (pick g).choose_spec.choose_spec (pick h).choose_spec.choose_spec)]
  exact count_sum _ _ _

private def split (G : Type u) [Group G] (n : ℕ) :
    (Fin (n+1) → G) ≃* G × (Fin n → G) :=
  { (Fin.consEquiv (fun _ : Fin (n+1) => G)).symm with map_mul' := fun _ _ => rfl }

lemma power (g : CC G) (n : ℕ) : CC (Fin n → G) := by
  induction n with
  | zero => exact conditions_of_finite _
  | succ n ih => exact quotient (product g ih) (split G n).symm.toMonoidHom (split G n).symm.surjective

lemma times (g : CC G) (T : Kind.{u}) (n : ℕ) :
    mult (power g n) T = n * mult g T := by
  induction n with
  | zero =>
    have empty : IsRemak (fun _ : Fin 0 => (⊥ : Subgroup (Fin 0 → G))) :=
      ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,Subsingleton.elim _ _⟩
    rw [mult_eq _ empty,zero_mul]
    simp [count]
  | succ n ih =>
    rw [iso (power g (n+1)) (product g (power g n)) (split G n), plus g (power g n), ih, Nat.succ_mul, add_comm]

lemma cancel (g : CC G) (h : CC H) (k : CC K) (e : G × H ≃* G × K) : Nonempty (H ≃* K) := by
  refine complete h k (funext fun T => ?_)
  have he := congrFun (iso (product g h) (product g k) e) T
  rw [plus g h,plus g k] at he
  exact Nat.add_left_cancel he

lemma roots (g : CC G) (h : CC H) (n : ℕ) (hn : 1 ≤ n) (e : (Fin n → G) ≃* (Fin n → H)) :
    Nonempty (G ≃* H) := by
  refine complete g h (funext fun T => ?_)
  have he := congrFun (iso (power g n) (power h n) e) T
  rw [times g,times h] at he
  exact Nat.eq_of_mul_eq_mul_left hn he

lemma byProduct (p : CC (G × H)) (e : G × H ≃* G × K) : Nonempty (H ≃* K) :=
  cancel (quotient p (MonoidHom.fst G H) fun x => ⟨(x,1),rfl⟩)
    (quotient p (MonoidHom.snd G H) fun x => ⟨(1,x),rfl⟩)
    (quotient (quotient p e.toMonoidHom e.surjective) (MonoidHom.snd G K) fun x => ⟨(1,x),rfl⟩) e

lemma byPower (n : ℕ) (hn : 1 ≤ n) (p : CC (Fin n → G))
    (e : (Fin n → G) ≃* (Fin n → H)) : Nonempty (G ≃* H) :=
  roots (quotient p (Pi.evalMonoidHom (fun _ => G) ⟨0,hn⟩) fun x => ⟨fun _ => x,rfl⟩)
    (quotient (quotient p e.toMonoidHom e.surjective) (Pi.evalMonoidHom (fun _ => H) ⟨0,hn⟩)
      fun x => ⟨fun _ => x,rfl⟩) n hn e

theorem remak :
    (CC G → CC H → CC K → Nonempty (G × H ≃* G × K) → Nonempty (H ≃* K)) ∧
    (CC G → CC H → ∀ n : ℕ, 1 ≤ n → Nonempty ((Fin n → G) ≃* (Fin n → H)) → Nonempty (G ≃* H)) ∧
    (CC (G × H) → Nonempty (G × H ≃* G × K) → Nonempty (H ≃* K)) ∧
    (∀ n : ℕ, 1 ≤ n → CC (Fin n → G) → Nonempty ((Fin n → G) ≃* (Fin n → H)) →
      Nonempty (G ≃* H)) ∧
    (∀ (W : Type u) [Group W], CC W → ∀ (L : Type u) [Group L], Nonempty (G ≃* L) →
      Nonempty (G × H ≃* W) → Nonempty (L × K ≃* W) → Nonempty (H ≃* K)) := by
  refine ⟨fun g h k ⟨e⟩ => cancel g h k e, fun g h n hn ⟨e⟩ => roots g h n hn e,
    fun p ⟨e⟩ => byProduct p e,fun n hn p ⟨e⟩ => byPower n hn p e,?_⟩
  rintro W _ w L _ ⟨f⟩ ⟨a⟩ ⟨b⟩
  exact byProduct (quotient w a.symm.toMonoidHom a.symm.surjective)
    (a.trans (b.symm.trans (MulEquiv.prodCongr f.symm (MulEquiv.refl K))))

end
end Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Cancel
