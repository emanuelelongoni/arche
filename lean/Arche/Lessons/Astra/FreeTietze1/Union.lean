import Arche.Lessons.Astra.FreeTietze1.Moves

namespace Arche.Lessons.Astra.FreeTietze1.Union
open Set Shared Moves
variable {A : Type*} {X Y Z : Set A} {R S T : Set (W A)}

lemma word (x : P X R) : ∃ w, Uses X w ∧ val X R w = x := by
  obtain ⟨u,rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨L,rfl⟩ : ∃ L, FreeGroup.mk L = u := Quot.exists_rep u
  let F := fun p : X × Bool => (p.1.val,p.2)
  refine ⟨L.map F,?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.1.property
  rw [val_mk]
  congr 1
  induction L with
  | nil => exact ev_nil _
  | cons p l ih =>
    rw [List.map_cons,ev_cons,ih,
      show FreeGroup.mk (p::l) = FreeGroup.mk [p] * FreeGroup.mk l from rfl]
    rcases p with ⟨⟨x,hx⟩,b⟩
    cases b <;> simp [F,letter,hx,FreeGroup.mk_eq_of,FreeGroup.mk_eq_inv_of]

private def defs (Y : Set A) (u : A → W A) := (fun y => eqn y (u y)) '' Y

private lemma okJoin (ok : Ok X R) {u : A → W A} (hu : ∀ y, Uses X (u y)) :
    Ok (X ∪ Y) (R ∪ defs Y u) := by
  rintro _ (hr|⟨y,hy,rfl⟩)
  · exact ok.mono subset_union_left _ hr
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Or.inr hy
    · exact Or.inl (hu y _ hp)

private lemma mapped {w : W A} (hw : Uses X w) (e : P X R ≃* P Z T)
    (keep : ∀ x ∈ X, e (gen X R x) = gen Z T x) :
    e (val X R w) = val Z T w := by
  exact (ev_map _ e.toMonoidHom _).trans (ev_congr hw keep)

private lemma manyGen (ok : Ok X R) (fy : Y.Finite) (dj : Disjoint X Y)
    (u : A → W A) (hu : ∀ y, Uses X (u y)) :
    ∃ e, Chain X R (X ∪ Y) (R ∪ defs Y u) Y.ncard e ∧
      ∀ x ∈ X, e (gen X R x) = gen (X ∪ Y) (R ∪ defs Y u) x := by
  induction Y, fy using Set.Finite.induction_on with
  | empty =>
    rw [show defs (∅ : Set A) u = ∅ from image_empty _,union_empty,union_empty,ncard_empty]
    exact ⟨_,Chain.refl X R,fun _ _ => rfl⟩
  | @insert y Y hy hY ih =>
    have n : y ∉ X ∪ Y := by
      rintro (hx|ht)
      · exact disjoint_left.mp dj hx (mem_insert _ _)
      · exact hy ht
    obtain ⟨e,he,k⟩ := ih (dj.mono_right (subset_insert y _))
    obtain ⟨d,hd,m,_⟩ := addGen (okJoin ok hu) n ((hu y).mono subset_union_left)
    rw [union_insert,show defs (insert y Y) u = insert (eqn y (u y)) (defs Y u) from
      image_insert_eq,union_insert,ncard_insert_of_notMem hy hY]
    refine ⟨_,Chain.trans he hd,fun x hx => ?_⟩
    rw [MulEquiv.trans_apply,k x hx,m x (Or.inl hx)]

private lemma manyRel (ok : Ok Z R) (os : Ok Z S) (fs : S.Finite)
    (killS : ∀ s ∈ S, val Z R s = 1) :
    ∃ e, Chain Z R Z (R ∪ S) S.ncard e ∧ ∀ x ∈ Z, e (gen Z R x) = gen Z (R ∪ S) x := by
  induction S, fs using Set.Finite.induction_on with
  | empty =>
    rw [union_empty,ncard_empty]
    exact ⟨_,Chain.refl Z R,fun _ _ => rfl⟩
  | @insert s S hs hS ih =>
    have os' : Ok Z S := fun t ht => os t (mem_insert_of_mem _ ht)
    obtain ⟨e,he,k⟩ := ih os' (fun t ht => killS t (mem_insert_of_mem _ ht))
    have nowOk : Ok Z (R ∪ S) := fun t ht => ht.elim (ok t) (os' t)
    have use := os s (mem_insert _ _)
    have now : val Z (R ∪ S) s = 1 := by
      rw [←mapped use e k,killS s (mem_insert _ _),map_one]
    obtain ⟨d,hd,m⟩ := addRel nowOk use now
    rw [union_insert,ncard_insert_of_notMem hs hS]
    refine ⟨_,Chain.trans he hd,fun x hx => ?_⟩
    rw [MulEquiv.trans_apply,k x hx,m x hx]

private lemma half (ok : Ok X R) (os : Ok Y S) (fx : X.Finite) (fy : Y.Finite)
    (fs : S.Finite) (dj : Disjoint X Y) (θ : P X R ≃* P Y S)
    (u v : A → W A)
    (hu : ∀ y, Uses X (u y) ∧ val X R (u y) = θ.symm (gen Y S y))
    (hv : ∀ x, Uses Y (v x) ∧ val Y S (v x) = θ (gen X R x))
    (hZ : Z = X ∪ Y) (hT : T = R ∪ defs Y u ∪ (S ∪ defs X v)) :
    ∃ e, Chain X R Z T (Y.ncard + (S.ncard + X.ncard)) e ∧
      (∀ x ∈ X, e (gen X R x) = gen Z T x) ∧
      (∀ y ∈ Y, e (θ.symm (gen Y S y)) = gen Z T y) := by
  subst Z T
  obtain ⟨e,he,k⟩ := manyGen ok fy dj u (fun y => (hu y).1)
  have ky (y) (hy : y ∈ Y) :
      e (θ.symm (gen Y S y)) = gen (X ∪ Y) (R ∪ defs Y u) y := by
    rw [←(hu y).2,mapped (hu y).1 e k]
    have h := kill (X := X ∪ Y) (R := R ∪ defs Y u)
      (w := eqn y (u y)) (Or.inr (mem_image_of_mem _ hy))
    rw [val,ev_eqn,inv_mul_eq_one] at h
    exact h.symm
  let ι := θ.symm.trans e
  have keep : ∀ y ∈ Y, ι (gen Y S y) = gen (X ∪ Y) (R ∪ defs Y u) y := ky
  have consequence : ∀ s ∈ S ∪ defs X v, val (X ∪ Y) (R ∪ defs Y u) s = 1 := by
    rintro s (hs|⟨x,hx,rfl⟩)
    · rw [←mapped (os _ hs) ι keep,kill hs,map_one]
    · rw [val,ev_eqn,inv_mul_eq_one]
      change _ = val (X ∪ Y) (R ∪ defs Y u) (v x)
      rw [←mapped (hv x).1 ι keep,(hv x).2]
      simp [ι,k _ hx]
  have ok' : Ok (X ∪ Y) (S ∪ defs X v) := by
    rw [union_comm X Y]
    exact okJoin os (fun x => (hv x).1)
  obtain ⟨d,hd,m⟩ := manyRel (okJoin ok (fun y => (hu y).1))
    ok' (fs.union (fx.image _)) consequence
  have bound : (S ∪ defs X v).ncard ≤ S.ncard + X.ncard :=
    (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_image_le fx) _)
  refine ⟨_,Chain.trans he (Chain.weaken hd bound),?_,?_⟩
  · intro x hx
    rw [MulEquiv.trans_apply,k x hx,m x (Or.inl hx)]
  · intro y hy
    rw [MulEquiv.trans_apply,ky y hy,m y (Or.inr hy)]

theorem disjoint (ok : Ok X R) (os : Ok Y S) (fx : X.Finite) (fy : Y.Finite)
    (fr : R.Finite) (fs : S.Finite) (dj : Disjoint X Y) (θ : P X R ≃* P Y S) :
    Chain X R Y S (Y.ncard + (S.ncard + X.ncard) + (X.ncard + (R.ncard + Y.ncard))) θ := by
  choose u hu using fun y => word (θ.symm (gen Y S y))
  choose v hv using fun x => word (θ (gen X R x))
  obtain ⟨e,he,ex,_⟩ := half ok os fx fy fs dj θ u v hu hv rfl rfl
  obtain ⟨d,hd,_,dx⟩ := half os ok fy fx fr dj.symm
    θ.symm v u hv hu (union_comm X Y) (union_comm (R ∪ defs Y u) (S ∪ defs X v))
  have eq : e.trans d.symm = θ := by
    have h : (e.trans d.symm).toMonoidHom = θ.toMonoidHom := by
      apply agree
      intro x hx
      change d.symm (e (gen X R x)) = θ (gen X R x)
      rw [d.symm_apply_eq,ex _ hx]
      exact (dx _ hx).symm
    exact MulEquiv.ext fun x => DFunLike.congr_fun h x
  exact eq ▸ Chain.trans he (Chain.symm hd)

end Arche.Lessons.Astra.FreeTietze1.Union
