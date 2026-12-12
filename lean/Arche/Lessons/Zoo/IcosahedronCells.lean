import Mathlib
import Arche.Lessons.Cosets.Lagrange
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.IcosahedronOrbit

namespace Arche.Lessons.Zoo.IcosahedronRotations
open Matrix MulAction Arche.Lessons.Linear RotationGroupsOfSolids
open scoped Pointwise
attribute [local instance] RotationGroupsOfSolids.action
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
local notation "V" => (Fin 3 → ℝ)
local notation "G" => (Rot ico)
local notation "φ" => Real.goldenRatio
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Direct image action on cells. -/
local instance cellAction : SMul G (Set V) := (inferInstance : MulAction G (Set V)).toSMul
attribute [local instance] vectorAction

-- faces-and-edges
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Edges and faces are cliques of size two and three respectively. -/
def cells (n : ℕ) : Set (Set V) := {s | s ⊆ ico ∧ s.ncard = n ∧ s.Pairwise edge}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Finiteness of the vertex set. -/
theorem finI : ico.Finite := (Set.finite_range u).union (Set.finite_range _)

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Finite incidence families. -/
theorem finCells (n : ℕ) : (cells n).Finite :=
  finI.powerset.subset fun _ h => h.1

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Symmetry of adjacency. -/
theorem swapEdge {x y : V} (h : edge x y) : edge y x := by
  unfold edge
  rw [← neg_sub x y,neg_dotProduct,dotProduct_neg,neg_neg]
  exact h

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Rotation acts by direct image. -/
theorem cellMove {n : ℕ} (g : G) {s : Set V} (h : s ∈ cells n) : g • s ∈ cells n := by
  change (fun x : V => g • x) '' s ∈ cells n
  refine ⟨Set.image_subset_iff.mpr (fun x hx => moves g (h.1 hx)),
    (Set.ncard_image_of_injective _ (MulAction.injective g)).trans h.2.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
  exact (edgeMove g x y).mpr (h.2.2 hx hy (fun e => ne (e ▸ rfl)))

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The vertex stabiliser count transports to every vertex. -/
theorem atVertex {x : V} (hx : x ∈ ico) : Nat.card (stabilizer G x) = 5 := by
  have h := count (H := G) x
  rw [orbit_eq_iff.mpr (groupAndOrbit.ge hx),groupAndOrbit,vertices,groupOrder] at h
  omega

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Cyclic labels for the neighbours. -/
def W (i : Fin 5) := u i.succ

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Consecutive pairs and diagonals are transported by R. -/
theorem pentagon (i : Fin 5) : edge (W i) (W (i+1)) ∧ ¬edge (W i) (W (i+2)) := by
  have t (j : Fin 5) : R • W j = W (j+1) := by
    unfold W; rw [show R • u j.succ = _ from turnI j.succ]; fin_cases j <;> rfl
  have base : edge (W 0) (W 1) ∧ ¬edge (W 0) (W 2) := by
    norm_num [edge,W,u,dotProduct,Fin.sum_univ_three]
    intro h
    linarith [Real.goldenRatio_sq,Real.goldenRatio_pos]
  have next (j : Fin 5) (h : edge (W j) (W (j+1)) ∧ ¬edge (W j) (W (j+2))) :
      edge (W (j+1)) (W (j+1+1)) ∧ ¬edge (W (j+1)) (W (j+1+2)) := by
    have a := (edgeMove R _ _).mpr h.1
    have b := mt (edgeMove R _ _).mp h.2
    rw [t,t] at a b
    rw [add_right_comm j 1 2]
    exact ⟨a,b⟩
  fin_cases i
  · exact base
  · exact next 0 base
  · exact next 1 (next 0 base)
  · exact next 2 (next 1 (next 0 base))
  · exact next 3 (next 2 (next 1 (next 0 base)))

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Every neighbouring pair on the pentagon is consecutive in some direction. -/
theorem consecutive (i j : Fin 5) (h : edge (W i) (W j)) : j = i+1 ∨ i = j+1 := by
  have cases : j = i ∨ j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases cases with rfl|a|a|rfl|rfl
  · simp [edge] at h
  · exact Or.inl a
  · exact Or.inr a
  · exact ((pentagon i).2 h).elim
  · exact ((pentagon j).2 (swapEdge h)).elim


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Removing the marked corner leaves one vertex or two. -/
theorem remaining {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n)
    {x : V} (hx : x ∈ s) :
    (n = 2 ∧ ∃ a, s \ {x} = {a}) ∨
    (n = 3 ∧ ∃ a b, a ≠ b ∧ s \ {x} = {a,b}) := by
  have h := Set.ncard_sdiff_singleton_add_one hx (finI.subset hs.1)
  rw [hs.2.1] at h
  rcases hn with rfl|rfl
  · exact Or.inl ⟨rfl,Set.ncard_eq_one.mp (by omega)⟩
  · exact Or.inr ⟨rfl,Set.ncard_eq_two.mp (by omega)⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The five possible incident cells at the first vertex. -/
def fan (n : ℕ) (i : Fin 5) : Set V :=
  if n = 2 then {u 0,W i} else {u 0,W i,W (i+1)}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Marking a vertex leaves at most five choices. -/
theorem cover {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n)
    (hx : u 0 ∈ s) : ∃ i, s = fan n i := by
  have get (a : V) (ha : a ∈ s \ {u 0}) : ∃ i, a = W i :=
    (neighbours a).mp ⟨hs.1 ha.1,hs.2.2 hx ha.1 (Ne.symm ha.2)⟩
  have eq : s = insert (u 0) (s \ {u 0}) := by ext; simp; grind
  rcases remaining hn hs hx with ⟨rfl,a,h⟩|⟨rfl,a,b,ne,h⟩
  · obtain ⟨i,rfl⟩ := get a (by simp [h])
    exact ⟨i,by rw [eq,h]; rfl⟩
  · have ha : a ∈ s \ {u 0} := by simp [h]
    have hb : b ∈ s \ {u 0} := by simp [h]
    obtain ⟨i,rfl⟩ := get a ha
    obtain ⟨j,rfl⟩ := get b hb
    rcases consecutive i j (hs.2.2 ha.1 hb.1 ne) with rfl|rfl
    · exact ⟨i,by rw [eq,h]; rfl⟩
    · exact ⟨j,by rw [eq,h,Set.pair_comm]; rfl⟩

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Count marked cells by injecting the incidences into twelve fans of size five. -/
theorem incidence {n : ℕ} (hn : n = 2 ∨ n = 3) : (cells n).ncard * n ≤ 60 := by
  classical
  let := (finCells n).fintype
  let := finI.fintype
  let (s : cells n) : Finite s.val := (finI.subset s.property.1).to_subtype
  let P := Σ s : cells n, ↥s.val
  let mark : P → ico := fun p => ⟨p.2.val,p.1.property.1 p.2.property⟩
  choose g hg using (show ∀ x : ico, ∃ g : G, g • u 0 = x.val from
    fun x => groupAndOrbit.ge x.property)
  have label (p : P) : ∃ i, p.1.val = g (mark p) • fan n i := by
    have mem : u 0 ∈ (g (mark p))⁻¹ • p.1.val := by
      exact ⟨p.2.val,p.2.property,by
        change (g (mark p))⁻¹ • (mark p).val = u 0
        rw [← hg (mark p),inv_smul_smul]⟩
    obtain ⟨i,hi⟩ := cover hn (cellMove _ p.1.property) mem
    exact ⟨i,by rw [← hi,smul_inv_smul]⟩
  choose i hi using label
  have inj : Function.Injective (fun p : P => (mark p,i p)) := by
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have e : p.1 = q.1 := Subtype.ext (by rw [hi p,a,b,← hi q])
    exact Sigma.ext e (by
      cases p; cases q; cases e
      exact heq_of_eq (Subtype.ext (congrArg (fun x : ico => x.val) a)))
  have bound := Nat.card_le_card_of_injective _ inj
  change Nat.card (Σ s : cells n, ↥s.val) ≤ Nat.card (↥ico × Fin 5) at bound
  rw [Nat.card_sigma,Nat.card_prod,show Nat.card ico = 12 from vertices] at bound
  have sz (s : cells n) : Nat.card s.val = n := s.property.2.1
  simp only [sz,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at bound
  rw [Nat.card_fin] at bound
  exact bound


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Equal radii from the vertex orbit. -/
theorem radius {x : V} (hx : x ∈ ico) : x ⬝ᵥ x = 1 + φ^2 := by
  obtain ⟨g,rfl⟩ := groupAndOrbit.ge hx
  exact (dot g.val (u 0) (u 0)).trans (by norm_num [u,dotProduct,Fin.sum_univ_three,pow_two]; linarith [Real.goldenRatio_sq])

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Adjacent vertices cannot be antipodes, so fixing both forces identity. -/
theorem twoFixed {x y : V} (hx : x ∈ ico) (hy : y ∈ ico) (e : edge x y)
    {k : G} (a : k • x = x) (b : k • y = y) : k = 1 := by
  by_contra ne
  rcases fixedPair ne a b ((radius hx).trans (radius hy).symm) with rfl|rfl
  · simp [edge] at e
  · unfold edge at e
    rw [sub_neg_eq_add,add_dotProduct,dotProduct_add,radius hx] at e
    nlinarith [Real.goldenRatio_sq,Real.goldenRatio_pos]

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Lagrange in a stabiliser, using the repository certificate. -/
theorem divides {H : Subgroup G} {k : G} (h : k ∈ H) : orderOf k ∣ Nat.card H := by
  have d := (Arche.Lessons.Cosets.Lagrange.orderDividesByCyclicSubgroup (⟨k,h⟩ : H)).1
  rwa [← Subgroup.orderOf_coe] at d

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. A fixed corner forces identity. A swap would have order two dividing five. -/
theorem corner {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n)
    {x : V} (hx : x ∈ s) {k : G} (hk : k ∈ stabilizer G s) (fix : k • x = x) : k = 1 := by
  have rest {a : V} (ha : a ∈ s \ {x}) : k • a ∈ s \ {x} :=
    ⟨(show k • s = s from hk).le ⟨a,ha.1,rfl⟩,
      fun h => ha.2 (MulAction.injective k ((show k • a = x from h).trans fix.symm))⟩
  have force {a : V} (ha : a ∈ s \ {x}) := @twoFixed x a (hs.1 hx) (hs.1 ha.1)
    (hs.2.2 hx ha.1 (Ne.symm ha.2))
  rcases remaining hn hs hx with ⟨_,a,h⟩|⟨_,a,b,ne,h⟩
  · have ha : a ∈ s \ {x} := by simp [h]
    exact force ha fix (by simpa [h] using rest ha)
  · have ha : a ∈ s \ {x} := by simp [h]
    have hb : b ∈ s \ {x} := by simp [h]
    have pa := rest ha
    have pb := rest hb
    simp only [h,Set.mem_insert_iff,Set.mem_singleton_iff] at pa pb
    rcases pa with pa|pa
    · exact force ha fix pa
    rcases pb with pb|pb
    · have sq : k^2 = 1 := force ha (by rw [pow_two,mul_smul,fix,fix])
        (by rw [pow_two,mul_smul,pa,pb])
      have d := divides (show k ∈ stabilizer G x from fix)
      rw [atVertex (hs.1 hx)] at d
      have ord := orderOf_dvd_iff_pow_eq_one.mpr sq
      have h2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp ord
      rcases h2 with o|o
      · exact orderOf_eq_one_iff.mp o
      rw [o] at d
      exact absurd d (by decide)
    · exact (ne (MulAction.injective k (pa.trans pb.symm))).elim

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Evaluation at one corner injects the stabiliser into the cell. -/
theorem boundStab {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n) :
    Nat.card (stabilizer G s) ≤ n := by
  have fin := finI.subset hs.1
  let := fin.to_subtype
  obtain ⟨x,hx⟩ := (Set.ncard_pos fin).mp (by rw [hs.2.1]; omega)
  let f : stabilizer G s → s := fun g =>
    ⟨g.val • x,(show g.val • s = s from g.property).le ⟨x,hx,rfl⟩⟩
  rw [← hs.2.1]
  apply Nat.card_le_card_of_injective f
  intro g h eq
  have e : g.val • x = h.val • x := congrArg Subtype.val eq
  have k := corner hn hs hx ((stabilizer G s).mul_mem
    ((stabilizer G s).inv_mem h.property) g.property) (by rw [mul_smul,e,inv_smul_smul])
  exact Subtype.ext (inv_mul_eq_one.mp k).symm

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Orbit–stabiliser forces both bounds to be sharp. -/
theorem facesAndEdges {n : ℕ} (hn : n = 2 ∨ n = 3) {s : Set V} (hs : s ∈ cells n) :
    orbit G s = cells n ∧ Nat.card (stabilizer G s) = n ∧ (cells n).ncard * n = 60 := by
  have sub : orbit G s ⊆ cells n := by rintro _ ⟨g,rfl⟩; exact cellMove g hs
  have a := Set.ncard_le_ncard sub (finCells n)
  have b := boundStab hn hs
  have c := incidence hn
  have d := count (H := G) s
  rw [groupOrder] at d
  have e := Nat.mul_le_mul_right (orbit G s).ncard b
  rw [Nat.mul_comm _ (orbit G s).ncard,d,Nat.mul_comm] at e
  have eq : orbit G s = cells n :=
    Set.eq_of_subset_of_ncard_le sub (by rcases hn with rfl|rfl <;> omega) (finCells n)
  rw [eq] at d
  have f : (cells n).ncard * n = 60 := by rw [eq] at e; omega
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left (by nlinarith) (d.trans f.symm),f⟩


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The five distinct neighbours at any vertex by transport of the list. -/
theorem fiveNeighbours {x : V} (hx : x ∈ ico) : {y ∈ ico | edge x y}.ncard = 5 := by
  obtain ⟨g,rfl⟩ := groupAndOrbit.ge hx
  have eq : {y ∈ ico | edge (g • u 0) y} = Set.range (fun i => g • W i) := by
    ext y
    constructor
    · rintro ⟨hy,e⟩
      have a := (edgeMove g⁻¹ _ _).mpr e
      rw [inv_smul_smul] at a
      obtain ⟨i,hi⟩ := (neighbours _).mp ⟨moves _ hy,a⟩
      exact ⟨i,by change g • u i.succ = y; rw [← hi,smul_inv_smul]⟩
    · rintro ⟨i,rfl⟩
      have a := (neighbours (W i)).mpr ⟨i,rfl⟩
      exact ⟨moves g a.1,(edgeMove g _ _).mpr a.2⟩
  have inj : Function.Injective W := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [W,u,funext_iff,Fin.forall_fin_succ] <;>
      linarith [Real.goldenRatio_pos]
  change {y ∈ ico | edge (g • u 0) y}.ncard = 5
  rw [eq,Set.ncard_range_of_injective (show Function.Injective (fun i => g • W i)
    from (MulAction.injective g).comp inj),Nat.card_fin]


/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The base edge. -/
def E₀ : Set V := {u 0,u 4}
/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The base face. -/
def F₀ : Set V := {u 0,u 1,u 5}

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Adjacent vertices are distinct. -/
theorem apart {x y : V} (h : edge x y) : x ≠ y := by
  rintro rfl
  simp [edge] at h

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Two adjacent vertices give an edge. -/
theorem pairCell {x y : V} (hx : x ∈ ico) (hy : y ∈ ico) (h : edge x y) :
    ({x,y} : Set V) ∈ cells 2 := by
  refine ⟨by rintro _ (rfl|rfl) <;> assumption,Set.ncard_eq_two.mpr ⟨x,y,apart h,rfl⟩,?_⟩
  rintro _ (rfl|rfl) _ (rfl|rfl) ne
  · exact (ne rfl).elim
  · exact h
  · exact swapEdge h
  · exact (ne rfl).elim

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The edge on the vertical axis. -/
theorem baseEdge : E₀ ∈ cells 2 :=
  pairCell (Or.inl ⟨0,rfl⟩) (Or.inl ⟨4,rfl⟩) ((neighbours _).mpr ⟨3,rfl⟩).2

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. The face in the positive octant. -/
theorem baseFace : F₀ ∈ cells 3 := by
  have a : edge (u 0) (u 1) := ((neighbours _).mpr ⟨0,rfl⟩).2
  have b : edge (u 0) (u 5) := ((neighbours _).mpr ⟨4,rfl⟩).2
  have c : edge (u 5) (u 1) := (pentagon 4).1
  have mem (i : Fin 6) : u i ∈ ico := Or.inl ⟨i,rfl⟩
  refine ⟨by rintro _ (rfl|rfl|rfl) <;> exact mem _,Set.ncard_eq_three.mpr
    ⟨_,_,_,apart a,apart b,(apart c).symm,rfl⟩,?_⟩
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl|rfl) ne <;>
    first | exact (ne rfl).elim | exact a | exact b | exact c | exact swapEdge a | exact swapEdge b | exact swapEdge c

/-- grp.zoo.a5-icosahedron.proof-act-on-five-inscribed-cubes. Thirty edges, twenty faces. -/
theorem cellCounts : (cells 2).ncard = 30 ∧ (cells 3).ncard = 20 := by
  have a := (facesAndEdges (Or.inl rfl) baseEdge).2.2
  have b := (facesAndEdges (Or.inr rfl) baseFace).2.2
  omega


