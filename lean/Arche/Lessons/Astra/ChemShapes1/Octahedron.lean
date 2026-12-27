import Arche.Lessons.Linear.SymmetryGroupsOfSolids

namespace Arche.Lessons.Astra.ChemShapes1.Octahedron
open Matrix Arche.Lessons.Linear RotationGroupsOfSolids SymmetryGroupsOfSolids

abbrev V := Fin 6
abbrev I := Fin 3
abbrev G := Fin 6 × Bool × Bool × Bool

/-- The six axis orders, first the cyclic ones. -/
def axes (k : V) : I → I :=
  ![![0,1,2], ![1,2,0], ![2,0,1], ![1,0,2], ![2,1,0], ![0,2,1]] k

def axis (v : V) : I := ⟨v.val % 3, by omega⟩
def pos (v : V) : Bool := decide (v.val < 3)
def corner (i : I) (s : Bool) : V := if s then ⟨i.val,by omega⟩ else ⟨i.val+3,by omega⟩
def signs (g : G) : I → Bool := ![g.2.1,g.2.2.1,g.2.2.2]
def act (g : G) (v : V) : V :=
  corner (axes g.1 (axis v)) (pos v == signs g (axis v))
def turn (g : G) : Bool := decide (g.1.val < 3) == ((g.2.1 == g.2.2.1) == g.2.2.2)

noncomputable section
local notation "S" => SymmetryGroupsOfSolids.Sym oct

def point (v : V) := colSign (axis v) (pos v)

private theorem idx (k : V) : Function.Injective (axes k) := by
  revert k
  unfold Function.Injective
  decide

def params (g : G) : Equiv.Perm I × (I → Bool) :=
  (Equiv.ofBijective (axes g.1) (Finite.injective_iff_bijective.mp (idx _)),signs g)

private theorem params_bij : Function.Bijective params := by
  have size : Nat.card G = Nat.card (Equiv.Perm I × (I → Bool)) := by
    rw [Nat.card_prod, Nat.card_prod (α := Equiv.Perm I), Nat.card_perm, Nat.card_fun]
    norm_num [G,V,I,Nat.factorial]
  apply (Nat.bijective_iff_injective_and_card params).mpr
  refine ⟨?_,size⟩
  rintro ⟨k,x,y,z⟩ ⟨l,a,b,c⟩ eq
  have key : ∀ k l : V, (∀ i, axes k i = axes l i) → k = l := by decide
  have ke := key k l fun i => DFunLike.congr_fun (congrArg Prod.fst eq) i
  have h := congrArg Prod.snd eq
  have ha : x = a := congrFun h 0
  have hb : y = b := congrFun h 1
  have hc : z = c := congrFun h 2
  simp [ke,ha,hb,hc]

def motion (g : G) : S := by
  let p := params g
  have orth : signedMatrix p ∈ orthogonalGroup I ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    change colSign (p.1 i) (p.2 i) ⬝ᵥ colSign (p.1 j) (p.2 j) = (1 : Matrix I I ℝ) i j
    by_cases h : i = j
    · subst j; cases p.2 i <;> simp [colSign,e]
    · cases p.2 i <;> cases p.2 j <;> simp [colSign,e,h,Ne.symm h]
  refine ⟨⟨signedMatrix p,orth⟩,(signedCount.1 _).mpr fun i => ?_⟩
  change signedMatrix p *ᵥ Pi.single i 1 ∈ oct
  rw [mulVec_single_one]
  change colSign (p.1 i) (p.2 i) ∈ oct
  exact ⟨p.1 i,by cases p.2 i <;> simp [colSign]⟩

theorem all_motions : Function.Bijective motion := by
  have : Finite S := (Nat.card_pos_iff.mp (show 0 < Nat.card S by rw [signedCount.2]; decide)).2
  apply (Nat.bijective_iff_injective_and_card motion).mpr
  refine ⟨?_,by rw [signedCount.2]; simp [G]⟩
  intro g h eq
  apply params_bij.1
  let p := params g
  let q := params h
  have cols (i : I) : p.1 i = q.1 i ∧ p.2 i = q.2 i := by
    have h := congrArg (fun m : S => m.val.val (p.1 i) i) eq
    change colSign (p.1 i) (p.2 i) (p.1 i) = colSign (q.1 i) (q.2 i) (p.1 i) at h
    by_cases he : p.1 i = q.1 i <;> cases hp : p.2 i <;> cases hq : q.2 i <;>
      norm_num [colSign,e,Pi.single_apply,hp,hq,he] at h <;> simp [he]
  exact Prod.ext (Equiv.ext fun i => (cols i).1) (funext fun i => (cols i).2)

theorem acts (g : G) (v : V) : (motion g).val.val *ᵥ point v = point (act g v) := by
  have key (i : I) (b : Bool) : point (corner i b) = colSign i b := by
    fin_cases i <;> cases b <;> rfl
  rw [act,key]
  change signedMatrix (params g) *ᵥ colSign (axis v) (pos v) = _
  have col : signedMatrix (params g) *ᵥ e (axis v) =
      colSign (axes g.1 (axis v)) (signs g (axis v)) := by
    rw [e,mulVec_single_one]; rfl
  cases hv : pos v <;> simp only [colSign, Bool.false_eq_true,ite_false,ite_true,
    mulVec_neg,col] <;> cases signs g (axis v) <;> simp

set_option maxHeartbeats 1000000 in
theorem determinant (g : G) : (motion g).val.val.det = if turn g then 1 else -1 := by
  change (signedMatrix (params g)).det = _
  obtain ⟨k,x,y,z⟩ := g
  have h : ∀ i j : I, ∀ b : Bool, colSign j b i = if i = j then (if b then 1 else -1) else 0 := by
    intro i j b
    cases b <;> by_cases hij : i = j <;> simp [hij,colSign,e]
  fin_cases k <;> norm_num [det_fin_three,signedMatrix,params,axes,signs,turn,h] <;>
    cases x <;> cases y <;> cases z <;> norm_num
end

/-- Changed corners are marked true. -/
def size (c : V → Bool) := (c 0).toNat + (c 1).toNat + (c 2).toNat +
  (c 3).toNat + (c 4).toNat + (c 5).toNat

def opposite (c : V → Bool) := (c 0 && c 3) || (c 1 && c 4) || (c 2 && c 5)

def standard (n : ℕ) (b : Bool) (i : V) : Bool :=
  decide (i = 0) || (if b then decide (i = 3) else decide (i = 1)) ||
    (decide (n = 3) && (if b then decide (i = 1) else decide (i = 2)))

def carries (g : G) (c d : V → Bool) : Prop := ∀ i, d (act g i) = c i

private theorem invariant : ∀ g : G, ∀ i : V,
    act g (i+3) = act g i + 3 := by decide

theorem act_bij (g : G) : Function.Bijective (act g) := by
  apply Finite.injective_iff_bijective.mp
  revert g
  unfold Function.Injective
  decide

private lemma opp (c : V → Bool) : opposite c ↔ ∃ i : V, c i ∧ c (i+3) := by
  simp only [opposite,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h,k⟩
    fin_cases i
    · exact .inl (.inl ⟨h,k⟩)
    · exact .inl (.inr ⟨h,k⟩)
    · exact .inr ⟨h,k⟩
    · exact .inl (.inl ⟨k,h⟩)
    · exact .inl (.inr ⟨k,h⟩)
    · exact .inr ⟨k,h⟩

private lemma same {c d : V → Bool} {g : G} (h : carries g c d) :
    opposite c = opposite d := by
  apply Bool.eq_iff_iff.mpr
  rw [opp,opp]
  constructor
  · rintro ⟨i,u,w⟩
    exact ⟨act g i, (h i).trans u, by rw [← invariant,h _,w]⟩
  · rintro ⟨j,u,w⟩
    obtain ⟨i,rfl⟩ := (act_bij g).2 j
    exact ⟨i, by rw [← h i,u],by rw [← h _,invariant,w]⟩

/-- Reflect in an unused coordinate plane, or exchange the selected
ends of x and y when the three axes are all used. -/
def mirrorOf (c : V → Bool) : G :=
  if !c 0 && !c 3 then (0,false,true,true)
  else if !c 1 && !c 4 then (0,true,false,true)
  else if !c 2 && !c 5 then (0,true,true,false)
  else (3,c 0 == c 1,c 0 == c 1,true)

set_option maxHeartbeats 3000000 in
private lemma sort (c : V → Bool) (hn : size c = 2 ∨ size c = 3) :
    (∃ g, turn g ∧ carries g c (standard (size c) (opposite c))) ∧
    turn (mirrorOf c) = false ∧ carries (mirrorOf c) c c ∧
    (∀ i, act (mirrorOf c) (act (mirrorOf c) i) = i) ∧
    (∃ i, act (mirrorOf c) i = i) := by
  have table : ∀ x y z a b e : Bool, let q : V → Bool := ![x,y,z,a,b,e]
      (size q = 2 ∨ size q = 3) →
      (∃ k : V, ∃ l m n : Bool, turn (k,l,m,n) ∧
          ∀ i, standard (size q) (opposite q) (act (k,l,m,n) i) = q i) ∧
      turn (mirrorOf q) = false ∧ (∀ i, q (act (mirrorOf q) i) = q i) ∧
      (∀ i, act (mirrorOf q) (act (mirrorOf q) i) = i) ∧
      (∃ i, act (mirrorOf q) i = i) := by decide
  have hc : ![c 0,c 1,c 2,c 3,c 4,c 5] = c := by funext i; fin_cases i <;> rfl
  have t := table (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  rw [hc] at t
  obtain ⟨⟨k,l,m,n,h⟩,r⟩ := t hn
  exact ⟨⟨(k,l,m,n),h⟩,r⟩

theorem vertices : Set.range point = oct := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨axis i,?_⟩
    unfold point
    cases pos i <;> simp [colSign]
  · rintro ⟨i,rfl|rfl⟩
    · exact ⟨corner i true, by fin_cases i <;> rfl⟩
    · exact ⟨corner i false, by fin_cases i <;> rfl⟩

theorem certificate :
    Set.range point = oct ∧ Function.Bijective params ∧
    Function.Bijective motion ∧ (∀ g i, (motion g).val.val *ᵥ point i = point (act g i)) ∧
    (∀ g, (motion g).val.val.det = if turn g then 1 else -1) ∧
    ∀ n : ℕ, n = 2 ∨ n = 3 →
      (∀ b, size (standard n b) = n ∧ opposite (standard n b) = b) ∧
      ∀ c, size c = n →
        (∀ b, (∃ g, turn g ∧ carries g c (standard n b)) ↔ opposite c = b) ∧
        (∀ b, (∃ g, carries g c (standard n b)) ↔ opposite c = b) ∧
        turn (mirrorOf c) = false ∧ carries (mirrorOf c) c c ∧
        (∀ i, act (mirrorOf c) (act (mirrorOf c) i) = i) ∧
        (∃ i, act (mirrorOf c) i = i) := by
  refine ⟨vertices,params_bij,all_motions,acts,determinant,?_⟩
  intro n hn
  have rep : ∀ b, size (standard n b) = n ∧ opposite (standard n b) = b := by
    rcases hn with rfl|rfl <;> decide
  refine ⟨rep,?_⟩
  intro c hc
  subst n
  obtain ⟨⟨g,t,h⟩,m⟩ := sort c hn
  exact ⟨fun b => ⟨fun ⟨_,_,u⟩ => (same u).trans (rep b).2,
    by rintro rfl; exact ⟨g,t,h⟩⟩,
    fun b => ⟨fun ⟨_,u⟩ => (same u).trans (rep b).2,
    by rintro rfl; exact ⟨g,h⟩⟩,m⟩

end Arche.Lessons.Astra.ChemShapes1.Octahedron
