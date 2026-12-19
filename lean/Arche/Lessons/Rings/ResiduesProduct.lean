import Arche.Lessons.Rings.ResiduesCombine
import Arche.Lessons.Rings.ResiduesEndomorphisms

set_option autoImplicit false
noncomputable section
namespace Arche.Residues

/-- x.ring.residues.product.solution, steps 1–5. The product property for arbitrary commutative B. -/
theorem productUniversal {B : Type*} [CommRing B]
    (h : ∀ p : Nat.Primes, B →+* families (reducePower p.val)) :
    ∃! F : B →+* families reduceAll, ∀ p : Nat.Primes, (restrict p.property.pos).comp F = h p := by
  let f := fun (p r : ℕ) (hp : p.Prime) (_ : 0 < r) =>
    (project (reducePower p) r).comp (h ⟨p, hp⟩)
  have primes (p : ℕ) (hp : p.Prime) (s r : ℕ) (hs : 0 < s) (hr : 0 < r)
      (d : s ≤ r) (b : B) : reducePower p s r d (f p r hp hr b) = f p s hp hs b :=
    (h ⟨p, hp⟩ b).property s r d
  have moduli := combine f primes
  obtain ⟨g, ⟨compatible, agree⟩, onlyFamily⟩ := moduli
  have limit := allLimit g compatible
  obtain ⟨F, coord, onlyLift⟩ := limit
  have components (p : Nat.Primes) : (restrict p.property.pos).comp F = h p := by
    apply RingHom.ext
    intro b
    apply Subtype.ext
    funext r
    change (restrict p.property.pos (F b)).val r = (h p b).val r
    rw [restrictAt, coord]
    cases r with
    | zero =>
      have single : Subsingleton (ZMod (p.val ^ 0)) := by
        rw [pow_zero]
        infer_instance
      exact single.elim _ _
    | succ r =>
      rw [agree p.val _ p.property (Nat.succ_pos r)]
      rfl
  have unique (G : B →+* families reduceAll)
      (hG : ∀ p : Nat.Primes, (restrict p.property.pos).comp G = h p) : G = F := by
    let u := fun n => (project reduceAll n).comp G
    have coherent (m n : Modulus) (d : m.val ∣ n.val) (b : B) :
        reduceAll m n d (u n b) = u m b := (G b).property m n d
    have powers (p r : ℕ) (hp : p.Prime) (hr : 0 < r) :
        u ⟨p ^ r, pow_pos hp.pos r⟩ = f p r hp hr := by
      apply RingHom.ext
      intro b
      exact (restrictAt hp.pos (G b) r).symm.trans
        (congrArg (fun y : families (reducePower p) => y.val r)
          (DFunLike.congr_fun (hG ⟨p, hp⟩) b))
    have same := onlyFamily u ⟨coherent, powers⟩
    apply onlyLift
    intro n b
    rw [← same]
    rfl
  exact ⟨F, components, unique⟩

/-- x.ring.residues.product.solution, step 6. θ collects the restrictions. -/
def toProduct : families reduceAll →+* ∀ p : Nat.Primes, families (reducePower p.val) :=
  RingHom.pi fun p => restrict p.property.pos

/-- x.ring.residues.product.solution, step 6. σ is supplied by the universal property at the projections. -/
def fromProduct : (∀ p : Nat.Primes, families (reducePower p.val)) →+* families reduceAll :=
  (productUniversal (fun p => Pi.evalRingHom
    (fun q : Nat.Primes => families (reducePower q.val)) p)).choose

/-- x.ring.residues.product.solution, step 6. The components of σ. -/
theorem fromProductRestrict (p : Nat.Primes) :
    (restrict p.property.pos).comp fromProduct =
      Pi.evalRingHom (fun q : Nat.Primes => families (reducePower q.val)) p :=
  (productUniversal (fun q => Pi.evalRingHom
    (fun t : Nat.Primes => families (reducePower t.val)) q)).choose_spec.1 p

/-- x.ring.residues.product.solution, step 6. θσ agrees with the identity in each coordinate. -/
theorem toFrom : toProduct.comp fromProduct = RingHom.id _ := by
  apply RingHom.ext
  intro x
  funext p
  exact DFunLike.congr_fun (fromProductRestrict p) x

/-- x.ring.residues.product.solution, step 6. Uniqueness for the restrictions gives σθ = id. -/
theorem fromTo : fromProduct.comp toProduct = RingHom.id _ := by
  apply (productUniversal (fun p => restrict p.property.pos)).unique
  · intro p
    rw [← RingHom.comp_assoc, fromProductRestrict]
    rfl
  · intro p
    rfl

/-- x.ring.residues.product.solution, step 6. The two composites exhibit θ as a ring isomorphism. -/
def productRing : families reduceAll ≃+* ∀ p : Nat.Primes, families (reducePower p.val) where
  toFun := toProduct
  invFun := fromProduct
  left_inv x := DFunLike.congr_fun fromTo x
  right_inv x := DFunLike.congr_fun toFrom x
  map_mul' := map_mul toProduct
  map_add' := map_add toProduct

/-- x.ring.residues.product.solution, step 7. Compose Φ with θ. -/
def endomorphismProduct : AddMonoid.End Circle ≃+* ∀ p : Nat.Primes, families (reducePower p.val) :=
  endomorphismRing.trans productRing


/-- x.ring.residues.product.solution, steps 1–7. Parts (a), (b), (c), including the integer description at every power. -/
theorem productSolution.{u} :
    (∀ (B : Type u) [CommRing B] (h : ∀ p : Nat.Primes, B →+* families (reducePower p.val)),
      ∃! F : B →+* families reduceAll, ∀ p : Nat.Primes, (restrict p.property.pos).comp F = h p) ∧
    (∃ θ : families reduceAll ≃+* ∀ p : Nat.Primes, families (reducePower p.val),
      ∀ x p, θ x p = restrict p.property.pos x) ∧
    ∃ T : AddMonoid.End Circle ≃+* ∀ p : Nat.Primes, families (reducePower p.val),
      (∀ f (p : Nat.Primes) (r : ℕ),
        fraction ⟨p.val ^ r, pow_pos p.property.pos r⟩ ((T f p).val r) =
          f (point (1 / (p.val : ℚ) ^ r))) ∧
      ∀ f (p : Nat.Primes) (r : ℕ) (a : ℤ),
        f (point (1 / (p.val : ℚ) ^ r)) = point (a / (p.val : ℚ) ^ r) →
          (T f p).val r = a := by
  refine ⟨fun _ _ h => productUniversal h, ⟨productRing, fun _ _ => rfl⟩,
    endomorphismProduct, ?_, ?_⟩
  · intro f p r
    rw [← Nat.cast_pow]
    exact numeratorsAt f ⟨p.val ^ r, pow_pos p.property.pos r⟩
  · intro f p r a ha
    let n : Modulus := ⟨p.val ^ r, pow_pos p.property.pos r⟩
    change (numerators f).val n = (a : ZMod n.val)
    apply fractionInjective n
    rw [numeratorsAt, fractionAt]
    simpa [n] using ha

/-- x.ring.residues.prime-product.solution, steps 1 and 2. Extension and product. -/
theorem primeProductSolution.{u} :
    (∀ (B : Type u) [CommRing B]
      (f : ∀ p r : ℕ, p.Prime → 0 < r → B →+* ZMod (p ^ r)),
    (∀ (p : ℕ) (hp : p.Prime) (s r : ℕ) (hs : 0 < s) (hr : 0 < r) (h : s ≤ r) (b : B),
      reducePower p s r h (f p r hp hr b) = f p s hp hs b) →
    ∃! g : ∀ n : Modulus, B →+* ZMod n.val,
      (∀ (m n : Modulus) (h : m.val ∣ n.val) (b : B), reduceAll m n h (g n b) = g m b) ∧
      ∀ (p r : ℕ) (hp : p.Prime) (hr : 0 < r), g ⟨p ^ r, pow_pos hp.pos r⟩ = f p r hp hr) ∧
    (∀ (B : Type u) [CommRing B] (h : ∀ p : Nat.Primes, B →+* families (reducePower p.val)),
      ∃! F : B →+* families reduceAll, ∀ p : Nat.Primes, (restrict p.property.pos).comp F = h p) ∧
    (∃ θ : families reduceAll ≃+* ∀ p : Nat.Primes, families (reducePower p.val),
      ∀ x p, θ x p = restrict p.property.pos x) ∧
    ∃ T : AddMonoid.End Circle ≃+* ∀ p : Nat.Primes, families (reducePower p.val),
      (∀ f (p : Nat.Primes) (r : ℕ),
        fraction ⟨p.val ^ r, pow_pos p.property.pos r⟩ ((T f p).val r) =
          f (point (1 / (p.val : ℚ) ^ r))) ∧
      ∀ f (p : Nat.Primes) (r : ℕ) (a : ℤ),
        f (point (1 / (p.val : ℚ) ^ r)) = point (a / (p.val : ℚ) ^ r) →
          (T f p).val r = a :=
  ⟨fun _ _ => combine, productSolution⟩

end Arche.Residues
