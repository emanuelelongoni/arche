import Mathlib

namespace Arche.RingCorrespondence
open Ideal.Quotient
noncomputable section
variable {R : Type*} [Ring R]

theorem additive (I : Ideal R) [I.IsTwoSided] :
    ∃ e : Set.Ici I.toAddSubgroup ≃o AddSubgroup (R ⧸ I),
      (∀ H, e H = H.val.map (mk I).toAddMonoidHom) ∧
      (∀ X, (e.symm X).val = X.comap (mk I).toAddMonoidHom) :=
  ⟨(QuotientAddGroup.comapMk'OrderIso I.toAddSubgroup).symm,fun _ => rfl,fun _ => rfl⟩

theorem member (I : Ideal R) [I.IsTwoSided] (H : AddSubgroup R)
    (hi : ∀ x ∈ I, x ∈ H) (r : R) :
    mk I r ∈ mk I '' (H : Set R) ↔ r ∈ H := by
  constructor
  · rintro ⟨h,hh,he⟩
    have d := hi (r-h) (Ideal.Quotient.eq.mp he.symm)
    simpa using H.add_mem d hh
  · exact fun h => ⟨r,h,rfl⟩

theorem subrings (I : Ideal R) [I.IsTwoSided] :
    ∃ e : {A : Subring R // (I : Set R) ⊆ A} ≃o Subring (R ⧸ I),
      (∀ A, e A = A.val.map (mk I)) ∧
      (∀ B, (e.symm B).val = B.comap (mk I)) := by
  let D := {A : Subring R // (I : Set R) ⊆ A}
  let f : D → Subring (R ⧸ I) := fun A => A.val.map (mk I)
  have read (A : D) (x : R) : mk I x ∈ f A ↔ x ∈ A.val :=
    member I A.val.toAddSubgroup (fun _ hx => A.property hx) x
  let g : Subring (R ⧸ I) → D := fun B =>
    ⟨{ B.toAddSubgroup.comap (mk I).toAddMonoidHom with
       one_mem' := show mk I 1 ∈ B by rw [map_one]; exact B.one_mem
       mul_mem' := by
         intro x y hx hy
         change mk I (x*y) ∈ B
         rw [map_mul]
         exact B.mul_mem hx hy }, fun x hx => show mk I x ∈ B by
           rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact B.zero_mem⟩
  have back (A : D) : g (f A) = A := Subtype.ext (Subring.ext (read A))
  have forth (B : Subring (R ⧸ I)) : f (g B) = B := by
    ext z
    obtain ⟨x,rfl⟩ := mk_surjective z
    exact read (g B) x
  have order (A B : D) : f A ≤ f B ↔ A ≤ B := by
    constructor
    · exact fun h x hx => (read B x).mp (h ((read A x).mpr hx))
    · rintro h _ ⟨x,hx,rfl⟩
      exact ⟨x,h hx,rfl⟩
  exact ⟨{ toFun := f, invFun := g, left_inv := back, right_inv := forth,
           map_rel_iff' := order _ _ }, fun _ => rfl, fun B => Subring.ext fun _ => Iff.rfl⟩

variable (I : TwoSidedIdeal R)
abbrev Q := R ⧸ I.asIdeal
def image (A : TwoSidedIdeal R) : TwoSidedIdeal (Q I) :=
  (A.asIdeal.map (mk I.asIdeal)).toTwoSided

theorem image_mem (A : TwoSidedIdeal R) (z : Q I) :
    z ∈ image I A ↔ ∃ x ∈ A, mk I.asIdeal x = z := by
  rw [image,Ideal.mem_toTwoSided,Ideal.mem_map_iff_of_surjective _ mk_surjective]
  rfl

theorem readIdeal (A : TwoSidedIdeal R) (h : I ≤ A) (x : R) :
    mk I.asIdeal x ∈ image I A ↔ x ∈ A := by
  rw [image_mem]
  exact member I.asIdeal A.asIdeal.toAddSubgroup (fun _ hx => h hx) x

def liftIdeal (B : TwoSidedIdeal (Q I)) : Set.Ici I :=
  let π := mk I.asIdeal
  let L : Ideal R := B.asIdeal.comap π
  have two : L.IsTwoSided := by
    constructor
    intro x r hx
    change π (x*r) ∈ B
    rw [map_mul]
    exact B.mul_mem_right _ _ hx
  ⟨L.toTwoSided,by
    intro x hx
    rw [Ideal.mem_toTwoSided]
    change mk I.asIdeal x ∈ B
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact B.zero_mem⟩

theorem lift_mem (B : TwoSidedIdeal (Q I)) (x : R) :
    x ∈ (liftIdeal I B).val ↔ mk I.asIdeal x ∈ B := by
  simp [liftIdeal,Ideal.mem_comap]

def ideals : Set.Ici I ≃o TwoSidedIdeal (Q I) where
  toFun A := image I A.val
  invFun := liftIdeal I
  left_inv A := Subtype.ext (SetLike.ext fun x => (lift_mem I _ x).trans (readIdeal I A.val A.property x))
  right_inv B := by
    apply SetLike.ext
    intro z
    obtain ⟨x,rfl⟩ := mk_surjective z
    exact (readIdeal I (liftIdeal I B).val (liftIdeal I B).property x).trans (lift_mem I B x)
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      exact (readIdeal I _ B.property x).mp (h ((readIdeal I _ A.property x).mpr hx))
    · intro h z hz
      obtain ⟨x,hx,rfl⟩ := (image_mem I A.val z).mp hz
      exact (image_mem I B.val _).mpr ⟨x,h hx,rfl⟩

theorem idealMaps :
    ∃ e : Set.Ici I ≃o TwoSidedIdeal (Q I),
      (∀ A z, z ∈ e A ↔ ∃ x ∈ A.val, mk I.asIdeal x = z) ∧
      (∀ B x, x ∈ (e.symm B).val ↔ mk I.asIdeal x ∈ B) :=
  ⟨ideals I, fun A => image_mem I A.val, lift_mem I⟩

theorem orderBoth :
    (∀ A B : {S : Subring R // (I.asIdeal : Set R) ⊆ S},
      A.val.map (mk I.asIdeal) ≤ B.val.map (mk I.asIdeal) ↔ A ≤ B) ∧
    ∀ A B : Set.Ici I, image I A.val ≤ image I B.val ↔ A ≤ B := by
  obtain ⟨f,h,_⟩ := subrings I.asIdeal
  refine ⟨fun A B => ?_,fun _ _ => (ideals I).map_rel_iff⟩
  rw [← h A,← h B]
  exact f.map_rel_iff

theorem maximalSimple : IsCoatom I ↔ IsSimpleRing (Q I) := by
  rw [isSimpleRing_iff, ← (ideals I).isSimpleOrder_iff, Set.isSimpleOrder_Ici_iff_isCoatom]

theorem whole (A : Type*) [Ring A] :
    ¬ IsCoatom (⊤ : TwoSidedIdeal A) ∧ Subsingleton (Q (⊤ : TwoSidedIdeal A)) := by
  refine ⟨fun h => h.1 rfl, ⟨?_⟩⟩
  intro x y
  obtain ⟨x,rfl⟩ := mk_surjective x
  obtain ⟨y,rfl⟩ := mk_surjective y
  exact Ideal.Quotient.eq.mpr (by simp)

theorem simpleField (A : Type*) [CommRing A] : IsSimpleRing A ↔ IsField A := by
  constructor
  · intro hs
    have simple : IsSimpleOrder (Ideal A) :=
      (TwoSidedIdeal.orderIsoIdeal (R := A)).isSimpleOrder_iff.mp hs.simple
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro a ha
    have hne : Ideal.span {a} ≠ (⊥ : Ideal A) := by
      intro h
      have ha' : a ∈ Ideal.span {a} := Ideal.subset_span (Set.mem_singleton a)
      rw [h] at ha'
      exact ha (Ideal.mem_bot.mp ha')
    have ht := (simple.eq_bot_or_eq_top (Ideal.span {a})).resolve_left hne
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp ht)
    exact ⟨b,hb.symm⟩
  · intro hf
    let : Nontrivial A := ⟨hf.exists_pair_ne⟩
    have simple : IsSimpleOrder (Ideal A) := by
      constructor
      intro J
      by_cases h : J = ⊥
      · exact Or.inl h
      obtain ⟨a,ha,ha0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr h)
      obtain ⟨b,hb⟩ := hf.mul_inv_cancel (fun he => ha0 (Ideal.mem_bot.mpr he))
      exact Or.inr ((Ideal.eq_top_iff_one J).mpr (hb ▸ J.mul_mem_right b ha))
    exact ⟨(TwoSidedIdeal.orderIsoIdeal (R := A)).isSimpleOrder_iff.mpr simple⟩

theorem field {A : Type*} [CommRing A] (J : TwoSidedIdeal A) :
    (IsCoatom J ↔ IsSimpleRing (Q J)) ∧ (IsSimpleRing (Q J) ↔ IsField (Q J)) ∧
      (IsField (Q J) ↔ IsCoatom J) :=
  ⟨maximalSimple J,simpleField _,((maximalSimple J).trans
    (simpleField _)).symm⟩

theorem powerLocal {A : Type*} [CommRing A] (M : Ideal A) [M.IsMaximal] (k : ℕ) (hk : 0 < k) :
    IsLocalRing (A ⧸ M^k) ∧ ∀ P : Ideal (A ⧸ M^k),
      P.IsMaximal ↔ P = M.map (mk (M^k)) := by
  have hle : M^k ≤ M := Ideal.pow_le_self hk.ne'
  let π := mk (M^k)
  let K := Ideal.comap π ⊥
  let e : Ideal (A ⧸ M^k) ≃o Set.Ici K := Ideal.relIsoOfSurjective π mk_surjective
  have above : K ≤ M := fun _ hx => hle (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hx))
  have hm : (M.map π).IsMaximal :=
    Ideal.isMaximal_def.mpr ((e.symm.isCoatom_iff ⟨M,above⟩).mpr
      ((Ideal.isMaximal_def.mp (inferInstance : M.IsMaximal)).Ici above))
  have uniq (P : Ideal (A ⧸ M^k)) (hP : P.IsMaximal) : P = M.map π := by
    let N := P.comap π
    have hn : N.IsMaximal := Ideal.isMaximal_def.mpr
      (IsCoatom.of_isCoatom_coe_Ici ((e.isCoatom_iff P).mpr hP.out))
    have hl : M ≤ N := by
      intro x hx
      apply hn.isPrime.mem_of_pow_mem k
      change mk (M^k) (x^k) ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx k)]
      exact P.zero_mem
    have eq : N = M := (Ideal.IsMaximal.eq_of_le inferInstance hn.ne_top hl).symm
    exact (Ideal.map_comap_of_surjective _ mk_surjective P).symm.trans
      (congrArg (Ideal.map (mk (M^k))) eq)
  exact ⟨IsLocalRing.of_unique_max_ideal ⟨_,hm,uniq⟩,fun P =>
    ⟨uniq P,fun e => e.symm ▸ hm⟩⟩
open Matrix in
theorem matrixFailure :
    let A := Matrix (Fin 2) (Fin 2) (ZMod 2)
    IsCoatom (⊥ : TwoSidedIdeal A) ∧ (⊥ : Ideal A)^1 = ⊥ ∧ ¬ IsLocalRing (A ⧸ (⊥ : Ideal A)) := by
  intro A
  constructor
  · refine ⟨bot_ne_top, ?_⟩
    intro J hj
    obtain ⟨x,hx,hx0⟩ := exists_mem_notMem_of_lt hj
    have hne : ∃ i j, x i j ≠ 0 := by
      by_contra! h
      have he : x = 0 := Matrix.ext (fun i j => h i j)
      exact hx0 (he.symm ▸ (⊥ : TwoSidedIdeal A).zero_mem)
    obtain ⟨i,j,hij⟩ := hne
    have one : x i j = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hij
    have units (p q : Fin 2) : single p q (1 : ZMod 2) ∈ J := by
      have hm := J.mul_mem_right _ (single j q 1) (J.mul_mem_left (single p i 1) x hx)
      have he := Matrix.single_mul_mul_single p i j q (1 : ZMod 2) x 1
      rw [one,one_mul,mul_one] at he
      rw [← he]
      exact hm
    have h1 : (1 : A) ∈ J := by
      have he : single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) + single 1 1 1 = (1:A) := by decide
      rw [← he]
      exact J.add_mem (units 0 0) (units 1 1)
    exact top_unique fun a _ => by simpa using J.mul_mem_left a 1 h1
  refine ⟨Submodule.pow_one _, ?_⟩
  intro hl
  let e := RingEquiv.quotientBot A
  let a : A := !![1,0;0,0]
  let b : A := !![0,0;0,1]
  have h : e.symm a + e.symm b = 1 := by
    rw [← map_add, show a + b = 1 by decide, map_one]
  have bad (x y : A) (hy : y ≠ 0) (hxy : x*y = 0) (hx : IsUnit (e.symm x)) : False := by
    have hu : IsUnit x := by simpa using hx.map e
    exact hy (hu.mul_right_inj.mp (by rw [hxy,mul_zero]))
  exact (hl.isUnit_or_isUnit_of_add_one h).elim
    (bad a b (by decide) (by decide)) (bad b a (by decide) (by decide))

def Stops {T : Type*} (c : ℕ → T) := ∃ n, ∀ m ≥ n, c m = c n
def OrderedChain {T : Type*} [PartialOrder T] (up : Bool) (c : ℕ → T) :=
  if up then Monotone c else Antitone c

def Condition (T : Type*) [PartialOrder T] (up : Bool) :=
  ∀ c : ℕ → T, OrderedChain up c → Stops c

theorem transport {T U : Type*} [PartialOrder T] [PartialOrder U] (up : Bool)
    {c : ℕ → T} (h : OrderedChain up c) {f : T → U} (hf : Monotone f) :
    OrderedChain up (fun i => f (c i)) := by
  cases up
  · exact fun _ _ he => hf ((show Antitone c from h) he)
  · exact fun _ _ he => hf ((show Monotone c from h) he)

theorem descend (up : Bool) (h : Condition (TwoSidedIdeal R) up) :
    Condition (TwoSidedIdeal (Q I)) up ∧ Condition (Set.Iic I) up := by
  constructor
  · intro c hc
    obtain ⟨n,hn⟩ := h (fun i => ((ideals I).symm (c i)).val)
      (transport up hc (f := fun J => ((ideals I).symm J).val)
        (fun _ _ hle => (ideals I).symm.monotone hle))
    exact ⟨n,fun m hm => (ideals I).symm.injective (Subtype.ext (hn m hm))⟩
  · intro c hc
    obtain ⟨n,hn⟩ := h (fun i => (c i).val)
      (transport up hc (f := Subtype.val) (fun _ _ hle => hle))
    exact ⟨n,fun m hm => Subtype.ext (hn m hm)⟩

theorem equalOfPieces (A B : TwoSidedIdeal R) (h : A ≤ B)
    (hi : A ⊓ I = B ⊓ I) (hq : image I A = image I B) : A = B := by
  refine le_antisymm h ?_
  intro x hx
  have hx' := (image_mem I B _).mpr ⟨x,hx,rfl⟩
  rw [← hq] at hx'
  obtain ⟨a,ha,he⟩ := (image_mem I A _).mp hx'
  have d : x - a ∈ B ⊓ I := ⟨B.sub_mem hx (h ha),Ideal.Quotient.eq.mp he.symm⟩
  rw [← hi] at d
  have hd : x-a ∈ A := (show A ⊓ I ≤ A from inf_le_left) d
  simpa using A.add_mem hd ha

theorem assemble (up : Bool) (hq : Condition (TwoSidedIdeal (Q I)) up)
    (hi : Condition (Set.Iic I) up) : Condition (TwoSidedIdeal R) up := by
  intro c hc
  let cut : TwoSidedIdeal R → Set.Iic I := fun J => ⟨J ⊓ I,show J ⊓ I ≤ I from inf_le_right⟩
  have monoCut : Monotone cut := fun _ _ h => inf_le_inf_right _ h
  have monoImage : Monotone (image I) := by
    intro A B h z hz
    obtain ⟨x,hx,rfl⟩ := (image_mem I A z).mp hz
    exact (image_mem I B _).mpr ⟨x,h hx,rfl⟩
  obtain ⟨p,hp⟩ := hi _ (transport up hc monoCut)
  obtain ⟨q,hq⟩ := hq _ (transport up hc monoImage)
  let n := max p q
  refine ⟨n,?_⟩
  intro m hm
  have hp' : p ≤ n := le_max_left _ _
  have hq' : q ≤ n := le_max_right _ _
  have hcut : c m ⊓ I = c n ⊓ I :=
    congrArg Subtype.val ((hp m (hp'.trans hm)).trans (hp n hp').symm)
  have he := (hq m (hq'.trans hm)).trans (hq n hq').symm
  cases up
  · exact equalOfPieces I _ _ ((show Antitone c from hc) hm) hcut he
  · exact (equalOfPieces I _ _ ((show Monotone c from hc) hm) hcut.symm he.symm).symm

theorem conditions (up : Bool) : Condition (TwoSidedIdeal R) up ↔
    Condition (TwoSidedIdeal (Q I)) up ∧ Condition (Set.Iic I) up :=
  ⟨descend I up,fun h => assemble I up h.1 h.2⟩

theorem dccDown (h : Condition (TwoSidedIdeal R) false) : Condition (TwoSidedIdeal (Q I)) false ∧ Condition (Set.Iic I) false := descend I false h
theorem dccUp (hq : Condition (TwoSidedIdeal (Q I)) false) (hi : Condition (Set.Iic I) false) : Condition (TwoSidedIdeal R) false := assemble I false hq hi

theorem acc : Condition (TwoSidedIdeal R) true ↔
    Condition (TwoSidedIdeal (Q I)) true ∧ Condition (Set.Iic I) true :=
  ⟨descend I true,fun h => assemble I true h.1 h.2⟩

/-- The positive-power quotient and the failure of the two-sided version. -/
theorem powerExercise {A : Type*} [CommRing A] (M : Ideal A) [M.IsMaximal] (k : ℕ) (hk : 0 < k) :
    (IsLocalRing (A ⧸ M^k) ∧ ∀ P : Ideal (A ⧸ M^k),
      P.IsMaximal ↔ P = M.map (mk (M^k))) ∧
    let B := Matrix (Fin 2) (Fin 2) (ZMod 2)
    IsCoatom (⊥ : TwoSidedIdeal B) ∧ (⊥ : Ideal B)^1 = ⊥ ∧
      ¬ IsLocalRing (B ⧸ (⊥ : Ideal B)) :=
  ⟨powerLocal M k hk, matrixFailure⟩

end
end Arche.RingCorrespondence
