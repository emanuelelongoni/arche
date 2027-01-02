import Mathlib
import Arche.Lessons.GroupProofs.FreeUniversal2.Hopfian


namespace Arche.Lessons.Astra.FreeSchreierIndexFormula1.Counting

noncomputable section
open Equiv Finset
open scoped Classical
variable {G Ω : Type} [Group G]
abbrev Act (G Ω : Type) [Group G] := G →* Perm Ω
abbrev Pointed (G Ω : Type) [Group G] := Act G Ω × Ω
def orb (p : Pointed G Ω) : Set Ω := Set.range fun g => p.1 g p.2
abbrev Trans (G Ω : Type) [Group G] := {p : Pointed G Ω // ∀ y, y ∈ orb p}

def stab (p : Pointed G Ω) : Subgroup G where
  carrier := {g | p.1 g p.2 = p.2}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change p.1 g p.2 = p.2 at hg
    change p.1 h p.2 = p.2 at hh
    change p.1 (g*h) p.2 = p.2
    rw [map_mul, Perm.mul_apply, hh, hg]
  inv_mem' := by
    intro g hg
    change p.1 g p.2 = p.2 at hg
    change p.1 g⁻¹ p.2 = p.2
    rw [map_inv, Perm.inv_def, Equiv.symm_apply_eq, hg]

def num (H : Subgroup G) (e : G ⧸ H ≃ Ω) : Pointed G Ω :=
  ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H)), e (1 : G)⟩

lemma num_apply (H : Subgroup G) (e : G ⧸ H ≃ Ω) (g h : G) :
    (num H e).1 g (e h) = e (↑(g*h) : G ⧸ H) := by
  change e (g • e.symm (e h)) = _
  rw [symm_apply_apply, MulAction.Quotient.smul_coe, smul_eq_mul]

lemma num_base (H : Subgroup G) (e : G ⧸ H ≃ Ω) (g : G) :
    (num H e).1 g (num H e).2 = e g := by
  have t := num_apply H e g 1
  rw [mul_one] at t
  exact t

lemma num_stab (H : Subgroup G) (e : G ⧸ H ≃ Ω) : stab (num H e) = H := by
  ext g
  change (num H e).1 g (num H e).2 = e (1 : G) ↔ _
  rw [num_base,e.apply_eq_iff_eq,eq_comm,QuotientGroup.eq,inv_one,one_mul]

lemma exists_num (p : Trans G Ω) : ∃ e : G ⧸ stab p.val ≃ Ω, num _ e = p.val := by
  have eq (g h : G) : (↑g : G ⧸ stab p.val) = ↑h ↔ p.val.1 g p.val.2 = p.val.1 h p.val.2 := by
    rw [QuotientGroup.eq]
    change p.val.1 (g⁻¹ * h) p.val.2 = p.val.2 ↔ _
    rw [map_mul, map_inv, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  let f : G ⧸ stab p.val → Ω := Quotient.lift (fun g => p.val.1 g p.val.2)
    (fun g h r => (eq g h).mp (Quotient.sound r))
  have bi : Function.Bijective f := by
    constructor
    · rintro ⟨g⟩ ⟨h⟩; exact (eq g h).mpr
    · intro y; obtain ⟨g,rfl⟩ := p.property y; exact ⟨↑g,rfl⟩
  let e := Equiv.ofBijective f bi
  refine ⟨e,Prod.ext ?_ ?_⟩
  · ext g y
    obtain ⟨⟨h⟩,rfl⟩ := e.surjective y
    refine (num_apply _ e g h).trans ?_
    change p.val.1 (g*h) p.val.2 = p.val.1 g (p.val.1 h p.val.2)
    rw [map_mul]; rfl
  change p.val.1 1 p.val.2 = p.val.2
  simp

abbrev Subs (G : Type) [Group G] (k : ℕ) := {H : Subgroup G // H.index = k}

lemma trans_count [Finite Ω] [Nonempty Ω] [Group.FG G] :
    Nat.card (Trans G Ω) = Nat.card (Subs G (Nat.card Ω)) * (Nat.card Ω).factorial := by
  have := Arche.Lessons.GroupProofs.FreeUniversal2.Hopfian.finite_subgroups_of_index
    (G := G) (Nat.card Ω) Nat.card_pos.ne'
  let := Fintype.ofFinite (Subs G (Nat.card Ω))
  let := Fintype.ofFinite Ω
  have fi (H : Subs G (Nat.card Ω)) : H.val.FiniteIndex := ⟨by rw [H.property]; exact Nat.card_pos.ne'⟩
  let label : (Σ H : Subs G (Nat.card Ω), (G ⧸ H.val ≃ Ω)) → Trans G Ω :=
    fun ⟨H,e⟩ => ⟨num H.val e, by
      intro y
      obtain ⟨⟨g⟩,rfl⟩ := e.surjective y
      exact ⟨g,num_base _ _ _⟩⟩
  have bi : Function.Bijective label := by
    constructor
    · rintro ⟨H,e⟩ ⟨L,d⟩ h
      have hh : num H.val e = num L.val d := congrArg Subtype.val h
      have he : H = L := Subtype.ext (by rw [← num_stab H.val e, hh, num_stab])
      subst L
      have hd : e = d := by
        ext ⟨g⟩
        exact (num_base H.val e g).symm.trans (by rw [hh]; exact num_base H.val d g)
      rw [hd]
    · intro p
      obtain ⟨e,he⟩ := exists_num p
      exact ⟨⟨⟨stab p.val,Nat.card_congr e⟩,e⟩,Subtype.ext he⟩
  rw [← Nat.card_congr (Equiv.ofBijective label bi), Nat.card_sigma]
  have term (H : Subs G (Nat.card Ω)) : Nat.card (G ⧸ H.val ≃ Ω) = (Nat.card Ω).factorial := by
    let := Fintype.ofFinite (G ⧸ H.val)
    have h : Fintype.card Ω = Fintype.card (G ⧸ H.val) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact H.property.symm
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq h.symm)]
    exact congrArg Nat.factorial (h.symm.trans Nat.card_eq_fintype_card.symm)
  simp only [term, sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]

def inside (ρ : Act G Ω) (p : Ω → Prop) (h : ∀ g x, p (ρ g x) ↔ p x) :
    Act G {x // p x} where
  toFun g := (ρ g).subtypePerm (h g)
  map_one' := by ext x; simp
  map_mul' g k := by
    ext x
    change ρ (g*k) x = ρ g (ρ k x)
    rw [map_mul]; rfl

def join (S : Finset Ω) (a : Trans G S) (b : Act G {x // x ∉ S}) : Pointed G Ω :=
  ⟨(Perm.subtypeCongrHom (· ∈ S)).comp (a.val.1.prod b),a.val.2.val⟩

lemma orb_join (S : Finset Ω) (a : Trans G S) (b : Act G {x // x ∉ S}) :
    orb (join S a b) = ↑S := by
  have act (g : G) : (join S a b).1 g (join S a b).2 = (a.val.1 g a.val.2).val :=
    Perm.subtypeCongr.left_apply_subtype _ _ _
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    dsimp only
    rw [act]
    exact (a.val.1 g a.val.2).property
  · intro hx
    obtain ⟨g,hg⟩ := a.property ⟨x,hx⟩
    exact ⟨g,(act g).trans (congrArg Subtype.val hg)⟩

lemma join_bij [Finite Ω] : Function.Bijective
    (fun p : Σ S : Finset Ω, Trans G S × Act G {x // x ∉ S} => join p.1 p.2.1 p.2.2) := by
  constructor
  · rintro ⟨S,a,b⟩ ⟨T,c,d⟩ h
    change join S a b = join T c d at h
    have eq : S = T := Finset.coe_injective (by rw [← orb_join S a b,h,orb_join])
    subst T
    have hh (g : G) : (a.val.1 g,b g) = (c.val.1 g,d g) :=
      Perm.subtypeCongrHom_injective (· ∈ S) (congrArg (fun p : Pointed G Ω => p.1 g) h)
    have ha : a = c := Subtype.ext (Prod.ext (MonoidHom.ext fun g => congrArg Prod.fst (hh g))
      (Subtype.ext (congrArg Prod.snd h)))
    have hb : b = d := MonoidHom.ext fun g => congrArg Prod.snd (hh g)
    rw [ha,hb]
  · intro q
    let _ := Fintype.ofFinite Ω
    let S := (orb q).toFinset
    have mem (x : Ω) : x ∈ S ↔ ∃ g, q.1 g q.2 = x := Set.mem_toFinset (s := orb q) (a := x)
    have stable (g : G) (x : Ω) : q.1 g x ∈ S ↔ x ∈ S := by
      rw [mem,mem]
      constructor
      · rintro ⟨h,hh⟩
        exact ⟨g⁻¹*h,by rw [map_mul,Perm.mul_apply,hh,map_inv,Perm.inv_def,Equiv.symm_apply_apply]⟩
      rintro ⟨h,rfl⟩
      exact ⟨g*h,by rw [map_mul];rfl⟩
    let y : S := ⟨q.2,(mem _).mpr ⟨1,by simp⟩⟩
    let a : Trans G S := ⟨⟨inside q.1 (· ∈ S) stable,y⟩,by
      intro z
      obtain ⟨g,h⟩ := (mem _).mp z.property
      exact ⟨g,Subtype.ext h⟩⟩
    let b := inside q.1 (· ∉ S) (fun g x => not_congr (stable g x))
    refine ⟨⟨S,a,b⟩, Prod.ext ?_ rfl⟩
    ext g x
    change (a.val.1 g).subtypeCongr (b g) x = q.1 g x
    by_cases h : x ∈ S
    · rw [Perm.subtypeCongr.left_apply _ _ h]; rfl
    rw [Perm.subtypeCongr.right_apply _ _ h]; rfl

abbrev F (n : ℕ) := FreeGroup (Fin n)
def N (n k : ℕ) := Nat.card (Subs (F n) k)

instance actFinite (n : ℕ) [Finite Ω] : Finite (Act (F n) Ω) :=
  Finite.of_equiv _ (FreeGroup.lift : (Fin n → Perm Ω) ≃ Act (F n) Ω)

lemma card_act (n : ℕ) [Finite Ω] :
    Nat.card (Act (F n) Ω) = (Nat.card Ω).factorial ^ n := by
  rw [← Nat.card_congr (FreeGroup.lift : (Fin n → Perm Ω) ≃ Act (F n) Ω),
    Nat.card_fun, Nat.card_perm, Nat.card_fin]



lemma decompose (n k : ℕ) :
    k.factorial ^ n * k =
      ∑ S : Finset (Fin k), Nat.card (Trans (F n) S) * ((k-S.card).factorial ^ n) := by
  have h := Nat.card_congr (Equiv.ofBijective _ (join_bij (G := F n) (Ω := Fin k)))
  rw [Nat.card_sigma, Nat.card_prod,card_act,Nat.card_fin] at h
  refine h.symm.trans (sum_congr rfl fun S _ => ?_)
  rw [Nat.card_prod,card_act]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

lemma total (n k : ℕ) :
    k * k.factorial ^ n =
      ∑ i ∈ range k, (k-(i+1)).factorial ^ n * N (n+1) (i+1) := by
  have h := decompose (n+1) k
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin, sum_range_succ'] at h
  have zero : Nat.card (Trans (F (n+1)) (∅ : Finset (Fin k))) = 0 := by
    have : IsEmpty (Trans (F (n+1)) (∅ : Finset (Fin k))) :=
      ⟨fun p => Finset.notMem_empty _ p.val.2.property⟩
    simp
  simp only [powersetCard_zero, sum_singleton, zero, zero_mul, add_zero] at h
  apply mul_left_cancel₀ (Nat.factorial_pos k).ne'
  rw [mul_sum]
  calc
    _ = k.factorial ^ (n+1) * k := by rw [pow_succ]; ring
    _ = _ := h
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      have le : i+1 ≤ k := mem_range.mp hi
      have t (S : Finset (Fin k)) (hs : S ∈ powersetCard (i+1) univ) :
          Nat.card (Trans (F (n+1)) S) * (k-S.card).factorial ^ (n+1) =
            N (n+1) (i+1) * (i+1).factorial * (k-(i+1)).factorial ^ (n+1) := by
        have eq := (mem_powersetCard.mp hs).2
        have : Nonempty S := by
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
          exact ⟨⟨x,hx⟩⟩
        rw [trans_count,Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe,eq]
        rfl
      rw [sum_congr rfl t, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
          pow_succ]
      calc
        _ = k.choose (i+1) * (i+1).factorial * (k-(i+1)).factorial *
            ((k-(i+1)).factorial ^ n * N (n+1) (i+1)) := by ring
        _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial le]


def transitive (π : Fin n → Perm Ω) : Prop :=
  ∀ x y : Ω, ∃ σ ∈ Subgroup.closure (Set.range π), σ x = y

lemma unrestricted (π : Fin n → Perm Ω) (x : Ω) :
    transitive π ↔ ∀ y, y ∈ orb (G := F n) (FreeGroup.lift π,x) := by
  unfold transitive
  rw [← FreeGroup.range_lift_eq_closure]
  constructor
  · intro h y
    obtain ⟨_,⟨g,rfl⟩,hg⟩ := h x y
    exact ⟨g,hg⟩
  intro h y z
  obtain ⟨g,hg⟩ := h y
  obtain ⟨k,hk⟩ := h z
  change FreeGroup.lift π g x = y at hg
  change FreeGroup.lift π k x = z at hk
  refine ⟨_,⟨k*g⁻¹,rfl⟩,?_⟩
  rw [map_mul,map_inv,Perm.mul_apply,← hg, Perm.inv_def,Equiv.symm_apply_apply,hk]

lemma connected (n k : ℕ) :
    Nat.card {π : Fin n → Perm (Fin (k+1)) // transitive π} = k.factorial * N n (k+1) := by
  let e : {π : Fin n → Perm (Fin (k+1)) // transitive π} × Fin (k+1) ≃
      Trans (F n) (Fin (k+1)) := {
    toFun := fun p => ⟨(FreeGroup.lift p.1.val,p.2),(unrestricted _ _).mp p.1.property⟩
    invFun := fun p => (⟨FreeGroup.lift.symm p.val.1,(unrestricted _ p.val.2).mpr
      (by rw [Equiv.apply_symm_apply]; exact p.property)⟩,p.val.2)
    left_inv := fun p => Prod.ext (Subtype.ext (Equiv.symm_apply_apply _ _)) rfl
    right_inv := fun p => Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) rfl) }
  have h := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_fin,trans_count,Nat.card_fin,Nat.factorial_succ] at h
  apply mul_right_cancel₀ (Nat.succ_ne_zero k)
  exact h.trans (by unfold N; ac_rfl)

lemma recurrence (n k : ℕ) :
    N (n+1) (k+1) = (k+1) * (k+1).factorial ^ n -
      ∑ i ∈ range k, (k-i).factorial ^ n * N (n+1) (i+1) := by
  have t := total n (k+1)
  rw [sum_range_succ] at t
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_self, Nat.factorial_zero, one_pow, one_mul] at t
  omega

lemma base (n : ℕ) : N (n+1) 1 = 1 := by simpa using recurrence n 0

lemma two (n : ℕ) : N (n+1) 2 = 2^(n+1) - 1 := by
  simpa [base, Nat.factorial, pow_succ', mul_comm] using recurrence n 1

theorem certificate :
    (∀ n k : ℕ, Nat.card {π : Fin n → Perm (Fin (k+1)) // transitive π} =
      k.factorial * N n (k+1)) ∧
    (∀ n : ℕ, N (n+1) 1 = 1 ∧ N (n+1) 2 = 2^(n+1) - 1 ∧
      ∀ k : ℕ, N (n+1) (k+1) = (k+1) * (k+1).factorial ^ n -
        ∑ i ∈ range k, (k-i).factorial ^ n * N (n+1) (i+1)) ∧
    [1,2,3,4,5].map (N 2) = [1,3,13,71,461] ∧
    [1,2,3,4].map (N 3) = [1,7,97,2143] := by
  refine ⟨connected,fun n => ⟨base n,two n,recurrence n⟩,?_,?_⟩
  · have a := recurrence 1 4; have b := recurrence 1 3; have c := recurrence 1 2; have d := two 1; have e := base 1
    norm_num [sum_range_succ, Nat.factorial] at *
    omega
  · have b := recurrence 2 3; have c := recurrence 2 2; have d := two 2; have e := base 2
    norm_num [sum_range_succ, Nat.factorial] at *
    omega

end

end Arche.Lessons.Astra.FreeSchreierIndexFormula1.Counting
