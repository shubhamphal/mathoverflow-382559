module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public section

namespace Mathoverflow382559

/-- A braided fusion category over `C`: a `C`-linear finite semisimple rigid monoidal category
with finite-dimensional morphism spaces, simple tensor unit, finitely many isomorphism classes of
simple objects, and a natural braiding satisfying both hexagon identities. -/
structure BraidedFusionCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  homAddCommGroup : ∀ X Y : Obj, AddCommGroup (Hom X Y)
  homModule : ∀ X Y : Obj, @Module ℂ (Hom X Y) _ (homAddCommGroup X Y).toAddCommMonoid
  homFiniteDimensional :
    ∀ X Y : Obj, @FiniteDimensional ℂ (Hom X Y) _ (homAddCommGroup X Y) (homModule X Y)
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  comp_add_left : ∀ {X Y Z : Obj} (f₁ f₂ : Hom X Y) (g : Hom Y Z),
    let _ := homAddCommGroup X Y; let _ := homAddCommGroup X Z
    comp (f₁ + f₂) g = comp f₁ g + comp f₂ g
  comp_add_right : ∀ {X Y Z : Obj} (f : Hom X Y) (g₁ g₂ : Hom Y Z),
    let _ := homAddCommGroup Y Z; let _ := homAddCommGroup X Z
    comp f (g₁ + g₂) = comp f g₁ + comp f g₂
  comp_smul_left : ∀ {X Y Z : Obj} (c : ℂ) (f : Hom X Y) (g : Hom Y Z),
    let _ := homAddCommGroup X Y; let _ := homModule X Y
    let _ := homAddCommGroup X Z; let _ := homModule X Z
    comp (c • f) g = c • comp f g
  comp_smul_right : ∀ {X Y Z : Obj} (c : ℂ) (f : Hom X Y) (g : Hom Y Z),
    let _ := homAddCommGroup Y Z; let _ := homModule Y Z
    let _ := homAddCommGroup X Z; let _ := homModule X Z
    comp f (c • g) = c • comp f g
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {X₁ X₂ Y₁ Y₂ : Obj}, Hom X₁ X₂ → Hom Y₁ Y₂ → Hom (tensor X₁ Y₁) (tensor X₂ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensor X Y)
  tensor_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (f₁ : Hom X₁ X₂) (f₂ : Hom X₂ X₃) (g₁ : Hom Y₁ Y₂) (g₂ : Hom Y₂ Y₃),
    tensorHom (comp f₁ f₂) (comp g₁ g₂) = comp (tensorHom f₁ g₁) (tensorHom f₂ g₂)
  tensor_add_left : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f₁ f₂ : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    let _ := homAddCommGroup X₁ X₂; let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom (f₁ + f₂) g = tensorHom f₁ g + tensorHom f₂ g
  tensor_add_right : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : Hom X₁ X₂) (g₁ g₂ : Hom Y₁ Y₂),
    let _ := homAddCommGroup Y₁ Y₂; let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom f (g₁ + g₂) = tensorHom f g₁ + tensorHom f g₂
  tensor_smul_left : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (c : ℂ) (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    let _ := homAddCommGroup X₁ X₂; let _ := homModule X₁ X₂
    let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    let _ := homModule (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom (c • f) g = c • tensorHom f g
  tensor_smul_right : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (c : ℂ) (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    let _ := homAddCommGroup Y₁ Y₂; let _ := homModule Y₁ Y₂
    let _ := homAddCommGroup (tensor X₁ Y₁) (tensor X₂ Y₂)
    let _ := homModule (tensor X₁ Y₁) (tensor X₂ Y₂)
    tensorHom f (c • g) = c • tensorHom f g
  unit : Obj
  assoc : ∀ X Y Z : Obj, Hom (tensor (tensor X Y) Z) (tensor X (tensor Y Z))
  assocInv : ∀ X Y Z : Obj, Hom (tensor X (tensor Y Z)) (tensor (tensor X Y) Z)
  assoc_inv : ∀ X Y Z : Obj, comp (assoc X Y Z) (assocInv X Y Z) = id (tensor (tensor X Y) Z)
  inv_assoc : ∀ X Y Z : Obj, comp (assocInv X Y Z) (assoc X Y Z) = id (tensor X (tensor Y Z))
  assoc_natural : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj} (f : Hom X₁ X₂) (g : Hom Y₁ Y₂) (h : Hom Z₁ Z₂),
    comp (tensorHom (tensorHom f g) h) (assoc X₂ Y₂ Z₂) =
      comp (assoc X₁ Y₁ Z₁) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Hom (tensor unit X) X
  leftUnitorInv : ∀ X : Obj, Hom X (tensor unit X)
  leftUnitor_inv : ∀ X : Obj, comp (leftUnitor X) (leftUnitorInv X) = id (tensor unit X)
  inv_leftUnitor : ∀ X : Obj, comp (leftUnitorInv X) (leftUnitor X) = id X
  leftUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id unit) f) (leftUnitor Y) = comp (leftUnitor X) f
  rightUnitor : ∀ X : Obj, Hom (tensor X unit) X
  rightUnitorInv : ∀ X : Obj, Hom X (tensor X unit)
  rightUnitor_inv : ∀ X : Obj, comp (rightUnitor X) (rightUnitorInv X) = id (tensor X unit)
  inv_rightUnitor : ∀ X : Obj, comp (rightUnitorInv X) (rightUnitor X) = id X
  rightUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom f (id unit)) (rightUnitor Y) = comp (rightUnitor X) f
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assoc W X Y) (id Z))
      (comp (assoc W (tensor X Y) Z) (tensorHom (id W) (assoc X Y Z))) =
      comp (assoc (tensor W X) Y Z) (assoc W X (tensor Y Z))
  triangle : ∀ X Y : Obj,
    comp (assoc X unit Y) (tensorHom (id X) (leftUnitor Y)) = tensorHom (rightUnitor X) (id Y)
  leftDual : Obj → Obj
  lev : ∀ X : Obj, Hom (tensor (leftDual X) X) unit
  lcoev : ∀ X : Obj, Hom unit (tensor X (leftDual X))
  lzigzag_left : ∀ X : Obj,
    comp (leftUnitorInv X)
      (comp (tensorHom (lcoev X) (id X))
        (comp (assoc X (leftDual X) X)
          (comp (tensorHom (id X) (lev X)) (rightUnitor X)))) = id X
  lzigzag_right : ∀ X : Obj,
    comp (rightUnitorInv (leftDual X))
      (comp (tensorHom (id (leftDual X)) (lcoev X))
        (comp (assocInv (leftDual X) X (leftDual X))
          (comp (tensorHom (lev X) (id (leftDual X))) (leftUnitor (leftDual X))))) =
      id (leftDual X)
  rightDual : Obj → Obj
  rev : ∀ X : Obj, Hom (tensor X (rightDual X)) unit
  rcoev : ∀ X : Obj, Hom unit (tensor (rightDual X) X)
  rzigzag_left : ∀ X : Obj,
    comp (rightUnitorInv X)
      (comp (tensorHom (id X) (rcoev X))
        (comp (assocInv X (rightDual X) X)
          (comp (tensorHom (rev X) (id X)) (leftUnitor X)))) = id X
  rzigzag_right : ∀ X : Obj,
    comp (leftUnitorInv (rightDual X))
      (comp (tensorHom (rcoev X) (id (rightDual X)))
        (comp (assoc (rightDual X) X (rightDual X))
          (comp (tensorHom (id (rightDual X)) (rev X)) (rightUnitor (rightDual X))))) =
      id (rightDual X)
  zero : Obj
  zero_initial : ∀ X : Obj, Subsingleton (Hom zero X)
  zero_terminal : ∀ X : Obj, Subsingleton (Hom X zero)
  biproduct : Obj → Obj → Obj
  inl : ∀ X Y : Obj, Hom X (biproduct X Y)
  inr : ∀ X Y : Obj, Hom Y (biproduct X Y)
  fst : ∀ X Y : Obj, Hom (biproduct X Y) X
  snd : ∀ X Y : Obj, Hom (biproduct X Y) Y
  inl_fst : ∀ X Y : Obj, comp (inl X Y) (fst X Y) = id X
  inr_snd : ∀ X Y : Obj, comp (inr X Y) (snd X Y) = id Y
  inl_snd : ∀ X Y : Obj,
    let _ := homAddCommGroup X Y
    comp (inl X Y) (snd X Y) = 0
  inr_fst : ∀ X Y : Obj,
    let _ := homAddCommGroup Y X
    comp (inr X Y) (fst X Y) = 0
  biproduct_total : ∀ X Y : Obj,
    let _ := homAddCommGroup (biproduct X Y) (biproduct X Y)
    comp (fst X Y) (inl X Y) + comp (snd X Y) (inr X Y) = id (biproduct X Y)
  SimpleIdx : Type
  simpleFintype : Fintype SimpleIdx
  simple : SimpleIdx → Obj
  simple_end_finrank : ∀ i : SimpleIdx,
    @Module.finrank ℂ (Hom (simple i) (simple i)) _
      (homAddCommGroup (simple i) (simple i)).toAddCommMonoid
      (homModule (simple i) (simple i)) = 1
  simple_hom_subsingleton : ∀ i j : SimpleIdx, i ≠ j → Subsingleton (Hom (simple i) (simple j))
  semisimple : ∀ X : Obj,
    let _ := homAddCommGroup X X
    ∃ (n : ℕ) (idx : Fin n → SimpleIdx)
      (inj : ∀ k : Fin n, Hom (simple (idx k)) X)
      (proj : ∀ k : Fin n, Hom X (simple (idx k))),
      (∀ k : Fin n, comp (inj k) (proj k) = id (simple (idx k))) ∧
      (∀ j k : Fin n, j ≠ k →
        @Eq (Hom (simple (idx j)) (simple (idx k))) (comp (inj j) (proj k))
          (@Zero.zero _ (homAddCommGroup (simple (idx j)) (simple (idx k))).toZero)) ∧
      ∑ k : Fin n, comp (proj k) (inj k) = id X
  unit_simple :
    @Module.finrank ℂ (Hom unit unit) _
      (homAddCommGroup unit unit).toAddCommMonoid (homModule unit unit) = 1
  braid : ∀ X Y : Obj, Hom (tensor X Y) (tensor Y X)
  braidInv : ∀ X Y : Obj, Hom (tensor Y X) (tensor X Y)
  braid_inv : ∀ X Y : Obj, comp (braid X Y) (braidInv X Y) = id (tensor X Y)
  inv_braid : ∀ X Y : Obj, comp (braidInv X Y) (braid X Y) = id (tensor Y X)
  braid_natural : ∀ {X₁ X₂ Y₁ Y₂ : Obj} (f : Hom X₁ X₂) (g : Hom Y₁ Y₂),
    comp (tensorHom f g) (braid X₂ Y₂) = comp (braid X₁ Y₁) (tensorHom g f)
  hexagon_forward : ∀ X Y Z : Obj,
    comp (assoc X Y Z) (comp (braid X (tensor Y Z)) (assoc Y Z X)) =
      comp (tensorHom (braid X Y) (id Z))
        (comp (assoc Y X Z) (tensorHom (id Y) (braid X Z)))
  hexagon_reverse : ∀ X Y Z : Obj,
    comp (assocInv X Y Z) (comp (braid (tensor X Y) Z) (assocInv Z X Y)) =
      comp (tensorHom (id X) (braid Y Z))
        (comp (assocInv X Z Y) (tensorHom (braid X Z) (id Y)))

/-- Canonical additive group instance on morphism spaces of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instHomAddCommGroup (B : BraidedFusionCat) (X Y : B.Obj) :
    AddCommGroup (B.Hom X Y) :=
  B.homAddCommGroup X Y

/-- Canonical complex vector space instance on morphism spaces of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instHomModule (B : BraidedFusionCat) (X Y : B.Obj) :
    Module ℂ (B.Hom X Y) :=
  B.homModule X Y

/-- Canonical finite-dimensionality instance on morphism spaces of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instHomFiniteDimensional (B : BraidedFusionCat) (X Y : B.Obj) :
    FiniteDimensional ℂ (B.Hom X Y) :=
  B.homFiniteDimensional X Y

/-- Canonical `Fintype` instance on the simple-object index set of a `BraidedFusionCat`. -/
instance BraidedFusionCat.instSimpleFintype (B : BraidedFusionCat) : Fintype B.SimpleIdx :=
  B.simpleFintype

/-- An isomorphism between two objects in a `BraidedFusionCat`. -/
structure BraidedFusionCat.Iso (B : BraidedFusionCat) (X Y : B.Obj) where
  hom : B.Hom X Y
  inv : B.Hom Y X
  hom_inv : B.comp hom inv = B.id X
  inv_hom : B.comp inv hom = B.id Y

/-- Rank (cardinality of simple isomorphism classes) of a braided fusion category. -/
def BraidedFusionCat.rank (B : BraidedFusionCat) : ℕ :=
  Fintype.card B.SimpleIdx

/-- Symmetry `c_{Y,X} o c_{X,Y} = id_{X (x) Y}` for all `X, Y in B`. -/
def BraidedFusionCat.IsSymmetric (B : BraidedFusionCat) : Prop :=
  ∀ X Y : B.Obj, B.comp (B.braid X Y) (B.braid Y X) = B.id (B.tensor X Y)

/-- Muger transparency of `X in B`: `c_{Y,X} o c_{X,Y} = id_{X (x) Y}` for every `Y in B`. -/
def BraidedFusionCat.IsTransparent (B : BraidedFusionCat) (X : B.Obj) : Prop :=
  ∀ Y : B.Obj, B.comp (B.braid X Y) (B.braid Y X) = B.id (B.tensor X Y)

/-- Predicate that `X in B` decomposes as a finite direct sum of copies of the tensor unit `1`. -/
def BraidedFusionCat.IsUnitSum (B : BraidedFusionCat) (X : B.Obj) : Prop :=
  ∃ (n : ℕ) (inj : Fin n → B.Hom B.unit X) (proj : Fin n → B.Hom X B.unit),
    (∀ k : Fin n, B.comp (inj k) (proj k) = B.id B.unit) ∧
    (∀ j k : Fin n, j ≠ k → B.comp (inj j) (proj k) = 0) ∧
    ∑ k : Fin n, B.comp (proj k) (inj k) = B.id X

/-- Nondegeneracy of a braided fusion category `B`: every transparent object lies in `Vec_C`. -/
def BraidedFusionCat.IsNondegenerate (B : BraidedFusionCat) : Prop :=
  ∀ X : B.Obj, B.IsTransparent X → B.IsUnitSum X

/-- A unital associative algebra object `(A, mu, eta)` in a braided fusion category `B`. -/
structure AlgObj (B : BraidedFusionCat) where
  carrier : B.Obj
  mul : B.Hom (B.tensor carrier carrier) carrier
  one : B.Hom B.unit carrier
  mul_assoc :
    B.comp (B.tensorHom mul (B.id carrier)) mul =
      B.comp (B.assoc carrier carrier carrier) (B.comp (B.tensorHom (B.id carrier) mul) mul)
  one_mul : B.comp (B.tensorHom one (B.id carrier)) mul = B.leftUnitor carrier
  mul_one : B.comp (B.tensorHom (B.id carrier) one) mul = B.rightUnitor carrier

/-- An isomorphism of unital associative algebra objects in `B`. -/
structure AlgIso {B : BraidedFusionCat} (A C : AlgObj B) where
  toIso : B.Iso A.carrier C.carrier
  map_mul : B.comp A.mul toIso.hom = B.comp (B.tensorHom toIso.hom toIso.hom) C.mul
  map_one : B.comp A.one toIso.hom = C.one

/-- Predicate asserting that `U in Alg(B)` is isomorphic to the trivial unit algebra `(1,
lambda_1, id_1)` forming the multiplicative identity of the Morita monoid `Mor(B)`. -/
def IsUnitAlg {B : BraidedFusionCat} (U : AlgObj B) : Prop :=
  ∃ e : B.Iso U.carrier B.unit,
    B.comp U.one e.hom = B.id B.unit ∧
    B.comp U.mul e.hom = B.comp (B.tensorHom e.hom e.hom) (B.leftUnitor B.unit)

/-- Braided opposite multiplication `mu^{op} = mu o c_{A,A} : A (x) A -> A` of an algebra object
`A`. -/
def AlgObj.opMul {B : BraidedFusionCat} (A : AlgObj B) :
    B.Hom (B.tensor A.carrier A.carrier) A.carrier :=
  B.comp (B.braid A.carrier A.carrier) A.mul

/-- Predicate asserting that `Aop in Alg(B)` is isomorphic to the braided opposite algebra `A^{op} =
(A, mu_A o c_{A,A}, eta_A)` of `A`. -/
def IsOppositeAlg {B : BraidedFusionCat} (A Aop : AlgObj B) : Prop :=
  ∃ e : B.Iso Aop.carrier A.carrier,
    B.comp Aop.one e.hom = A.one ∧
    B.comp Aop.mul e.hom = B.comp (B.tensorHom e.hom e.hom) A.opMul

/-- An algebra object `A in Alg(B)` is antiautomorphic if `A ~= A^{op}` in `Alg(B)`. -/
def AlgObj.IsAntiautomorphic {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ Aop : AlgObj B, IsOppositeAlg A Aop ∧ Nonempty (AlgIso A Aop)

/-- Inverse-braiding opposite multiplication `mu^{revOp} = mu o c_{A,A}^{-1} : A (x) A -> A`. -/
def AlgObj.revOpMul {B : BraidedFusionCat} (A : AlgObj B) :
    B.Hom (B.tensor A.carrier A.carrier) A.carrier :=
  B.comp (B.braidInv A.carrier A.carrier) A.mul

/-- Predicate asserting that `Arop in Alg(B)` is isomorphic to `A^{revOp} = (A, mu_A o c^{-1},
eta_A)`. -/
def IsRevOppositeAlg {B : BraidedFusionCat} (A Arop : AlgObj B) : Prop :=
  ∃ e : B.Iso Arop.carrier A.carrier,
    B.comp Arop.one e.hom = A.one ∧
    B.comp Arop.mul e.hom = B.comp (B.tensorHom e.hom e.hom) A.revOpMul

/-- An algebra object `A in Alg(B)` is reverse-antiautomorphic if `A ~= A^{revOp}` in `Alg(B)`. -/
def AlgObj.IsRevAntiautomorphic {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ Arop : AlgObj B, IsRevOppositeAlg A Arop ∧ Nonempty (AlgIso A Arop)

/-- Multiplicity `dim_C Hom_B(1, A)` of the tensor unit `1` in an algebra object `A in Alg(B)`. -/
noncomputable def AlgObj.unitMultiplicity {B : BraidedFusionCat} (A : AlgObj B) : ℕ :=
  Module.finrank ℂ (B.Hom B.unit A.carrier)

/-- Connectedness (haploidy) `dim_C Hom_B(1, A) = 1` of an algebra object `A in Alg(B)`. -/
def AlgObj.IsConnected {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  Module.finrank ℂ (B.Hom B.unit A.carrier) = 1

/-- Separability of `A in Alg(B)`: `mu : A (x) A -> A` splits via an `(A, A)`-bimodule section. -/
def AlgObj.IsSeparable {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ s : B.Hom A.carrier (B.tensor A.carrier A.carrier),
    B.comp s A.mul = B.id A.carrier ∧
    B.comp A.mul s =
      B.comp (B.tensorHom (B.id A.carrier) s)
        (B.comp (B.assocInv A.carrier A.carrier A.carrier)
          (B.tensorHom A.mul (B.id A.carrier))) ∧
    B.comp A.mul s =
      B.comp (B.tensorHom s (B.id A.carrier))
        (B.comp (B.assoc A.carrier A.carrier A.carrier)
          (B.tensorHom (B.id A.carrier) A.mul))

/-- Middle-interchange multiplication on the braided tensor product `A (x)_B C`. -/
def braidedTensorMul {B : BraidedFusionCat} (A C : AlgObj B) :
    B.Hom (B.tensor (B.tensor A.carrier C.carrier) (B.tensor A.carrier C.carrier))
      (B.tensor A.carrier C.carrier) :=
  B.comp (B.assoc A.carrier C.carrier (B.tensor A.carrier C.carrier))
    (B.comp
      (B.tensorHom (B.id A.carrier)
        (B.comp (B.assocInv C.carrier A.carrier C.carrier)
          (B.comp (B.tensorHom (B.braid C.carrier A.carrier) (B.id C.carrier))
            (B.assoc A.carrier C.carrier C.carrier))))
      (B.comp (B.assocInv A.carrier A.carrier (B.tensor C.carrier C.carrier))
        (B.tensorHom A.mul C.mul)))

/-- Unit morphism `1 -> 1 (x) 1 -> A (x) C` of the braided tensor product `A (x)_B C`. -/
def braidedTensorOne {B : BraidedFusionCat} (A C : AlgObj B) :
    B.Hom B.unit (B.tensor A.carrier C.carrier) :=
  B.comp (B.leftUnitorInv B.unit) (B.tensorHom A.one C.one)

/-- Predicate asserting that `T in Alg(B)` is isomorphic to the braided tensor product `A (x)_B
C`. -/
def IsTensorAlg {B : BraidedFusionCat} (A C T : AlgObj B) : Prop :=
  ∃ e : B.Iso T.carrier (B.tensor A.carrier C.carrier),
    B.comp T.one e.hom = braidedTensorOne A C ∧
    B.comp T.mul e.hom = B.comp (B.tensorHom e.hom e.hom) (braidedTensorMul A C)

/-- A right `A`-module object in `B`. -/
structure RightMod {B : BraidedFusionCat} (A : AlgObj B) where
  carrier : B.Obj
  act : B.Hom (B.tensor carrier A.carrier) carrier
  act_assoc :
    B.comp (B.tensorHom act (B.id A.carrier)) act =
      B.comp (B.assoc carrier A.carrier A.carrier)
        (B.comp (B.tensorHom (B.id carrier) A.mul) act)
  act_one : B.comp (B.tensorHom (B.id carrier) A.one) act = B.rightUnitor carrier

/-- A morphism of right `A`-modules in `B`. -/
structure RightModHom {B : BraidedFusionCat} {A : AlgObj B} (M N : RightMod A) where
  hom : B.Hom M.carrier N.carrier
  comm : B.comp (B.tensorHom hom (B.id A.carrier)) N.act = B.comp M.act hom

/-- Identity morphism of a right `A`-module. -/
def RightModHom.id {B : BraidedFusionCat} {A : AlgObj B} (M : RightMod A) : RightModHom M M where
  hom := B.id M.carrier
  comm := Eq.trans (congrArg (fun h => B.comp h M.act) (B.tensor_id M.carrier A.carrier))
    (Eq.trans (B.id_comp M.act) (Eq.symm (B.comp_id M.act)))

/-- Diagrammatic composition of right `A`-module morphisms. -/
def RightModHom.comp {B : BraidedFusionCat} {A : AlgObj B} {L M N : RightMod A}
    (f : RightModHom L M) (g : RightModHom M N) : RightModHom L N where
  hom := B.comp f.hom g.hom
  comm := Eq.trans
    (congrArg (fun h => B.comp h N.act)
      (Eq.trans
        (congrArg (B.tensorHom (B.comp f.hom g.hom)) (Eq.symm (B.id_comp (B.id A.carrier))))
        (B.tensor_comp f.hom g.hom (B.id A.carrier) (B.id A.carrier))))
    (Eq.trans (B.comp_assoc _ _ N.act)
      (Eq.trans (congrArg (B.comp _) g.comm)
        (Eq.trans (Eq.symm (B.comp_assoc _ M.act g.hom))
          (Eq.trans (congrArg (fun h => B.comp h g.hom) f.comm)
            (B.comp_assoc L.act f.hom g.hom)))))

/-- Sum of two right `A`-module morphisms. -/
def RightModHom.add {B : BraidedFusionCat} {A : AlgObj B} {M N : RightMod A}
    (f g : RightModHom M N) : RightModHom M N where
  hom := f.hom + g.hom
  comm := Eq.trans
    (congrArg (fun h => B.comp h N.act) (B.tensor_add_left f.hom g.hom (B.id A.carrier)))
    (Eq.trans (B.comp_add_left _ _ N.act)
      (Eq.trans (congrArg₂ (· + ·) f.comm g.comm)
        (Eq.symm (B.comp_add_right M.act f.hom g.hom))))

/-- Complex scalar multiple of a right `A`-module morphism. -/
def RightModHom.smul {B : BraidedFusionCat} {A : AlgObj B} {M N : RightMod A}
    (c : ℂ) (f : RightModHom M N) : RightModHom M N where
  hom := c • f.hom
  comm := Eq.trans
    (congrArg (fun h => B.comp h N.act) (B.tensor_smul_left c f.hom (B.id A.carrier)))
    (Eq.trans (B.comp_smul_left c _ N.act)
      (Eq.trans (congrArg (c • ·) f.comm) (Eq.symm (B.comp_smul_right c M.act f.hom))))

/-- An isomorphism of right `A`-modules in `B`. -/
structure RightModIso {B : BraidedFusionCat} {A : AlgObj B} (M N : RightMod A) where
  hom : RightModHom M N
  inv : RightModHom N M
  hom_inv : (hom.comp inv).hom = B.id M.carrier
  inv_hom : (inv.comp hom).hom = B.id N.carrier

/-- Right `A`-action morphism `(V (x) M) (x) A -> V (x) M` of the left `B`-action on `Mod_B(A)`. -/
def leftTensorAct {B : BraidedFusionCat} {A : AlgObj B} (V : B.Obj) (M : RightMod A) :
    B.Hom (B.tensor (B.tensor V M.carrier) A.carrier) (B.tensor V M.carrier) :=
  B.comp (B.assoc V M.carrier A.carrier) (B.tensorHom (B.id V) M.act)

/-- Witness that `mod : RightMod A` carries the left `B`-action tensor product `V (x) M`. -/
structure LeftTensorData {B : BraidedFusionCat} {A : AlgObj B} (V : B.Obj) (M : RightMod A) where
  mod : RightMod A
  iso : B.Iso mod.carrier (B.tensor V M.carrier)
  act_eq : B.comp mod.act iso.hom =
    B.comp (B.tensorHom iso.hom (B.id A.carrier)) (leftTensorAct V M)

/-- A `C`-linear equivalence `Mod_B(A) ~= Mod_B(C)` of right module categories as left `B`-module
categories, equipped with coherent natural isomorphisms `F(V (x) M) ~= V (x) F(M)`. -/
structure ModuleCatEquiv {B : BraidedFusionCat} (A C : AlgObj B) where
  toFun : RightMod A → RightMod C
  invFun : RightMod C → RightMod A
  mapHom : ∀ {M N : RightMod A}, RightModHom M N → RightModHom (toFun M) (toFun N)
  invMapHom : ∀ {P Q : RightMod C}, RightModHom P Q → RightModHom (invFun P) (invFun Q)
  mapHom_id : ∀ M : RightMod A, mapHom (RightModHom.id M) = RightModHom.id (toFun M)
  mapHom_comp : ∀ {L M N : RightMod A} (f : RightModHom L M) (g : RightModHom M N),
    mapHom (f.comp g) = (mapHom f).comp (mapHom g)
  mapHom_add : ∀ {M N : RightMod A} (f g : RightModHom M N),
    mapHom (f.add g) = (mapHom f).add (mapHom g)
  mapHom_smul : ∀ {M N : RightMod A} (c : ℂ) (f : RightModHom M N),
    mapHom (f.smul c) = (mapHom f).smul c
  invMapHom_id : ∀ P : RightMod C, invMapHom (RightModHom.id P) = RightModHom.id (invFun P)
  invMapHom_comp : ∀ {P Q R : RightMod C} (f : RightModHom P Q) (g : RightModHom Q R),
    invMapHom (f.comp g) = (invMapHom f).comp (invMapHom g)
  invMapHom_add : ∀ {P Q : RightMod C} (f g : RightModHom P Q),
    invMapHom (f.add g) = (invMapHom f).add (invMapHom g)
  invMapHom_smul : ∀ {P Q : RightMod C} (c : ℂ) (f : RightModHom P Q),
    invMapHom (f.smul c) = (invMapHom f).smul c
  unitIso : ∀ M : RightMod A, RightModIso M (invFun (toFun M))
  unitIso_natural : ∀ {M N : RightMod A} (f : RightModHom M N),
    f.comp (unitIso N).hom = (unitIso M).hom.comp (invMapHom (mapHom f))
  counitIso : ∀ P : RightMod C, RightModIso (toFun (invFun P)) P
  counitIso_natural : ∀ {P Q : RightMod C} (f : RightModHom P Q),
    (mapHom (invMapHom f)).comp (counitIso Q).hom = (counitIso P).hom.comp f
  actIso : ∀ {V : B.Obj} {M : RightMod A}
    (dA : LeftTensorData V M) (dC : LeftTensorData V (toFun M)),
    RightModIso (toFun dA.mod) dC.mod
  actIso_natural : ∀ {V₁ V₂ : B.Obj} {M₁ M₂ : RightMod A}
    (dA₁ : LeftTensorData V₁ M₁) (dA₂ : LeftTensorData V₂ M₂)
    (dC₁ : LeftTensorData V₁ (toFun M₁)) (dC₂ : LeftTensorData V₂ (toFun M₂))
    (f : B.Hom V₁ V₂) (g : RightModHom M₁ M₂)
    (fgA : RightModHom dA₁.mod dA₂.mod) (fgC : RightModHom dC₁.mod dC₂.mod),
    B.comp fgA.hom dA₂.iso.hom = B.comp dA₁.iso.hom (B.tensorHom f g.hom) →
    B.comp fgC.hom dC₂.iso.hom = B.comp dC₁.iso.hom (B.tensorHom f (mapHom g).hom) →
    (mapHom fgA).comp (actIso dA₂ dC₂).hom = (actIso dA₁ dC₁).hom.comp fgC
  actIso_assoc : ∀ {V W : B.Obj} {M : RightMod A}
    (dWM_A : LeftTensorData W M) (dVWM_A : LeftTensorData V dWM_A.mod)
    (dT_A : LeftTensorData (B.tensor V W) M)
    (dWM_C : LeftTensorData W (toFun M)) (dVWM_C : LeftTensorData V dWM_C.mod)
    (dVFM_C : LeftTensorData V (toFun dWM_A.mod))
    (dT_C : LeftTensorData (B.tensor V W) (toFun M))
    (aA : RightModHom dT_A.mod dVWM_A.mod) (aC : RightModHom dT_C.mod dVWM_C.mod)
    (sC : RightModHom dVFM_C.mod dVWM_C.mod),
    B.comp aA.hom (B.comp dVWM_A.iso.hom (B.tensorHom (B.id V) dWM_A.iso.hom)) =
      B.comp dT_A.iso.hom (B.assoc V W M.carrier) →
    B.comp aC.hom (B.comp dVWM_C.iso.hom (B.tensorHom (B.id V) dWM_C.iso.hom)) =
      B.comp dT_C.iso.hom (B.assoc V W (toFun M).carrier) →
    B.comp sC.hom dVWM_C.iso.hom =
      B.comp dVFM_C.iso.hom (B.tensorHom (B.id V) (actIso dWM_A dWM_C).hom.hom) →
    ((mapHom aA).comp ((actIso dVWM_A dVFM_C).hom.comp sC)) =
      (actIso dT_A dT_C).hom.comp aC
  actIso_unit : ∀ {M : RightMod A}
    (dA : LeftTensorData B.unit M) (dC : LeftTensorData B.unit (toFun M))
    (uA : RightModHom dA.mod M) (uC : RightModHom dC.mod (toFun M)),
    uA.hom = B.comp dA.iso.hom (B.leftUnitor M.carrier) →
    uC.hom = B.comp dC.iso.hom (B.leftUnitor (toFun M).carrier) →
    (actIso dA dC).hom.comp uC = mapHom uA

/-- Morita equivalence `A ~_M C`: equivalence of `Mod_B(A)` and `Mod_B(C)` as left `B`-modules. -/
def MoritaEquiv {B : BraidedFusionCat} (A C : AlgObj B) : Prop :=
  Nonempty (ModuleCatEquiv A C)

/-- Two-sided invertibility of `[A]` in the Morita monoid `Mor(B)`. -/
def AlgObj.IsMoritaInvertible {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ (C T₁ T₂ U : AlgObj B),
    IsTensorAlg A C T₁ ∧ IsTensorAlg C A T₂ ∧ IsUnitAlg U ∧ MoritaEquiv T₁ U ∧ MoritaEquiv T₂ U

/-- Azumaya invertibility of `A in Alg(B)`: `A^{op} (x)_B A ~_M 1` and `A (x)_B A^{revOp} ~_M 1`. -/
def AlgObj.IsAzumaya {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  ∃ (Aop Arop T₁ T₂ U : AlgObj B),
    IsOppositeAlg A Aop ∧ IsRevOppositeAlg A Arop ∧
    IsTensorAlg Aop A T₁ ∧ IsTensorAlg A Arop T₂ ∧
    IsUnitAlg U ∧ MoritaEquiv T₁ U ∧ MoritaEquiv T₂ U

/-- Exact order `2` of `[A]` in `Mor(B)`: `A (x)_B A ~_M 1` and `A !~_M 1`. -/
def AlgObj.HasMoritaOrderTwo {B : BraidedFusionCat} (A : AlgObj B) : Prop :=
  (∃ T U : AlgObj B, IsTensorAlg A A T ∧ IsUnitAlg U ∧ MoritaEquiv T U) ∧
  ∀ U : AlgObj B, IsUnitAlg U → ¬ MoritaEquiv A U

/-- A normalized complex 2-cocycle `beta in Z^2(G, C^*)` on a group `G`. -/
def IsNormTwoCocycle {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  (∀ g h : G, β g h ≠ 0) ∧
  (∀ g : G, β 1 g = 1 ∧ β g 1 = 1) ∧
  ∀ g h k : G, β g h * β (g * h) k = β h k * β g (h * k)

/-- A normalized `{+1, -1}`-valued 2-cocycle `beta in Z^2(G, {+-1}) <= Z^2(G, C^*)`. -/
def IsSignCocycle {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  IsNormTwoCocycle β ∧ ∀ g h : G, β g h * β g h = 1

/-- A complex 2-coboundary `beta(g, h) = c(g) c(h) c(g h)^{-1} in B^2(G, C^*)`. -/
def IsCoboundary {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  ∃ c : G → ℂ, (∀ g : G, c g ≠ 0) ∧ ∀ g h : G, β g h = c g * c h * (c (g * h))⁻¹

/-- A normalized 2-cocycle `beta in Z^2(G, C^*)` whose class in `H^2(G, C^*)` satisfies `[beta]^2
= 1`. -/
def IsTwoTorsionCocycle {G : Type} [Group G] (β : G → G → ℂ) : Prop :=
  IsNormTwoCocycle β ∧ IsCoboundary (fun g h => β g h * β g h)

/-- A finite-dimensional complex `beta`-projective representation `(V, rho)` of a group `G`. -/
structure ProjRep (G : Type) [Group G] (β : G → G → ℂ) where
  V : Type
  addCommGroup : AddCommGroup V
  module : @Module ℂ V _ addCommGroup.toAddCommMonoid
  finiteDimensional : @FiniteDimensional ℂ V _ addCommGroup module
  ρ : G → @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) V V
    addCommGroup.toAddCommMonoid addCommGroup.toAddCommMonoid module module
  map_one : ρ 1 = @LinearMap.id ℂ V _ addCommGroup.toAddCommMonoid module
  map_mul : ∀ g h : G,
    let _ := addCommGroup; let _ := module
    (ρ g).comp (ρ h) = β g h • ρ (g * h)

/-- Canonical `AddCommGroup` instance on `ProjRep.V`. -/
instance ProjRep.instAddCommGroup {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) :
    AddCommGroup R.V :=
  R.addCommGroup

/-- Canonical `Module C` instance on `ProjRep.V`. -/
instance ProjRep.instModule {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) :
    Module ℂ R.V :=
  R.module

/-- Canonical `FiniteDimensional C` instance on `ProjRep.V`. -/
instance ProjRep.instFiniteDimensional {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) :
    FiniteDimensional ℂ R.V :=
  R.finiteDimensional

/-- Nonvanishing `dim_C R.V > 0` of a projective representation `R`. -/
def ProjRep.IsNonzero {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  0 < Module.finrank ℂ R.V

/-- Irreducibility of a finite-dimensional `beta`-projective representation `R`. -/
def ProjRep.IsIrreducible {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  R.IsNonzero ∧
    ∀ W : Submodule ℂ R.V, (∀ (g : G) (v : R.V), v ∈ W → R.ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- `chi`-twisted self-duality `R* ~= chi (x) R` for a 1-dimensional character `chi : G ->* C^*`. -/
def ProjRep.IsTwistedSelfDual {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  ∃ (χ : G →* ℂˣ) (T : R.V ≃ₗ[ℂ] Module.Dual ℂ R.V),
    ∀ (g : G) (v w : R.V), T (R.ρ g v) (R.ρ g w) = (χ g : ℂ) * T v w

/-- Existence of a nondegenerate `eps`-symmetric (`eps in {1, -1}`) `chi`-equivariant bilinear
form. -/
def ProjRep.HasSignedTwistedForm {G : Type} [Group G] {β : G → G → ℂ} (R : ProjRep G β) : Prop :=
  ∃ (χ : G →* ℂˣ) (ε : ℂ) (Φ : R.V →ₗ[ℂ] R.V →ₗ[ℂ] ℂ),
    (ε = 1 ∨ ε = -1) ∧
    (∀ v : R.V, (∀ w : R.V, Φ v w = 0) → v = 0) ∧
    (∀ v w : R.V, Φ w v = ε * Φ v w) ∧
    ∀ (g : G) (v w : R.V), Φ (R.ρ g v) (R.ρ g w) = (χ g : ℂ) * Φ v w

/-- Canonical symmetric braided fusion category realization of `Rep_C(G)` for a finite group `G`,
identifying objects with `ProjRep G 1`, morphisms with `G`-equivariant linear maps, braiding with
the standard flip, and `endAlg hbeta R hR` with the conjugation matrix algebra `End_C(R.V)`. -/
structure RepModel (G : Type) [Group G] [Fintype G] where
  cat : BraidedFusionCat
  isSymmetric : cat.IsSymmetric
  endAlg : ∀ {β : G → G → ℂ}, IsNormTwoCocycle β → ∀ R : ProjRep G β, R.IsNonzero → AlgObj cat
  toRep : cat.Obj → ProjRep G (fun _ _ => 1)
  hom_unit_iff : ∀ X : cat.Obj,
    (0 < Module.finrank ℂ (cat.Hom cat.unit X) ↔
      ∃ v : (toRep X).V, v ≠ 0 ∧ ∀ g : G, (toRep X).ρ g v = v)
  endAlg_carrier_equiv : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    ∃ e : (toRep (endAlg hβ R hR).carrier).V ≃ₗ[ℂ] (R.V →ₗ[ℂ] R.V),
      ∀ (g : G) (f : (toRep (endAlg hβ R hR).carrier).V),
        (e ((toRep (endAlg hβ R hR).carrier).ρ g f)).comp (R.ρ g) = (R.ρ g).comp (e f)
  endAlg_sep_azumaya : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    (endAlg hβ R hR).IsSeparable ∧ (endAlg hβ R hR).IsAzumaya
  endAlg_morita : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R₁ R₂ : ProjRep G β) (h₁ : R₁.IsNonzero) (h₂ : R₂.IsNonzero),
    MoritaEquiv (endAlg hβ R₁ h₁) (endAlg hβ R₂ h₂)
  endAlg_trivial_iff : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero) (U : AlgObj cat),
    IsUnitAlg U → (MoritaEquiv (endAlg hβ R hR) U ↔ IsCoboundary β)
  endAlg_classify : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero) (Y : AlgObj cat),
    MoritaEquiv (endAlg hβ R hR) Y →
    ∃ (S : ProjRep G β) (hS : S.IsNonzero), Nonempty (AlgIso Y (endAlg hβ S hS))
  endAlg_dict : ∀ {β : G → G → ℂ} (hβ : IsSignCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    ((endAlg hβ.1 R hR).IsConnected ↔ R.IsIrreducible) ∧
    (R.IsIrreducible → ((endAlg hβ.1 R hR).IsAntiautomorphic ↔ R.IsTwistedSelfDual))

/-- Canonical nondegenerate braided fusion category realization of the Drinfeld center `Z(Vec_G)`
of a finite group `G` as finite-dimensional complex Yetter-Drinfeld modules over `G`, together with
the grade-`1` matrix Azumaya algebra constructor `gradeOneEndAlg hbeta R hR`. -/
structure DrinfeldCenterModel (G : Type) [Group G] [Fintype G] where
  cat : BraidedFusionCat
  isNondegenerate : cat.IsNondegenerate
  toRep : cat.Obj → ProjRep G (fun _ _ => 1)
  gradeProj : ∀ (X : cat.Obj), G → ((toRep X).V →ₗ[ℂ] (toRep X).V)
  gradeProj_spec : ∀ X : cat.Obj,
    (∀ g : G, (gradeProj X g).comp (gradeProj X g) = gradeProj X g) ∧
    (∀ g h : G, g ≠ h → (gradeProj X g).comp (gradeProj X h) = 0) ∧
    (∑ g : G, gradeProj X g = LinearMap.id) ∧
    ∀ (k g : G) (v : (toRep X).V),
      (toRep X).ρ k (gradeProj X g v) = gradeProj X (k * g * k⁻¹) ((toRep X).ρ k v)
  gradeOneEndAlg : ∀ {β : G → G → ℂ}, IsNormTwoCocycle β → ∀ R : ProjRep G β, R.IsNonzero →
    AlgObj cat
  endAlg_sep_azumaya : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero),
    (gradeOneEndAlg hβ R hR).IsSeparable ∧ (gradeOneEndAlg hβ R hR).IsAzumaya
  endAlg_trivial_iff : ∀ {β : G → G → ℂ} (hβ : IsNormTwoCocycle β)
    (R : ProjRep G β) (hR : R.IsNonzero) (U : AlgObj cat),
    IsUnitAlg U → (MoritaEquiv (gradeOneEndAlg hβ R hR) U ↔ IsCoboundary β)

/-- Carrier `(Z / 2kZ) x (Z / 2kZ) x (Z / kZ)` of the Heisenberg central quotient `K(k)` of order
`4 k^3` (`k >= 1`). -/
structure HeisenbergQuot (k : ℕ) where
  a : ZMod (2 * k)
  b : ZMod (2 * k)
  d : ZMod k

/-- Central commutator generator `c_k = (0, 0, 1) = [(1, 0, 0), (0, 1, 0)]`
of `HeisenbergQuot k`. -/
def HeisenbergQuot.centralGen (k : ℕ) : HeisenbergQuot k :=
  ⟨0, 0, 1⟩

/-- Group multiplication `(a_1, b_1, d_1) * (a_2, b_2, d_2) = (a_1 + a_2, b_1 + b_2, d_1 + d_2 +
a_1 b_2)` on `HeisenbergQuot k`. -/
def HeisenbergQuot.mulOp {k : ℕ} (p q : HeisenbergQuot k) : HeisenbergQuot k :=
  ⟨p.a + q.a, p.b + q.b, p.d + q.d + ((p.a.val * q.b.val : ℕ) : ZMod k)⟩

/-- Normalized `{+1, -1}`-valued 2-cocycle `beta_k` on `HeisenbergQuot k` classifying the stem
extension `1 -> {+-1} -> Heis(Z / 2kZ) -> K(k) -> 1`. -/
def heisenbergSignCocycle (k : ℕ) (p q : HeisenbergQuot k) : ℂ :=
  if (p.d.val + q.d.val + p.a.val * q.b.val) % (2 * k) < k then 1 else -1

/-- The sharp minimum-order (`32`) finite group `K32 = HeisenbergQuot 2`. -/
def K32 : Type :=
  HeisenbergQuot 2

/-- The order-`512` two-mode Heisenberg central quotient `K512 = (Z/4Z)^4 x (Z/2Z)`. -/
structure K512 where
  a : ZMod 4
  b : ZMod 4
  u : ZMod 4
  v : ZMod 4
  d : ZMod 2

/-- Central commutator involution `c = (0, 0, 0, 0, 1)` of `K512`. -/
def K512.centralInv : K512 :=
  ⟨0, 0, 0, 0, 1⟩

/-- Group multiplication on `K512`. -/
def K512.mulOp (p q : K512) : K512 :=
  ⟨p.a + q.a, p.b + q.b, p.u + q.u, p.v + q.v,
    p.d + q.d + ((p.a.val * q.b.val + p.u.val * q.v.val : ℕ) : ZMod 2)⟩

/-- Normalized `{+1, -1}`-valued 2-cocycle on `K512` with `beta(c, c) = -1`. -/
def k512SignCocycle (p q : K512) : ℂ :=
  if (p.d.val + q.d.val + p.a.val * q.b.val + p.u.val * q.v.val) % 4 < 2 then 1 else -1

/-- A pointed connected algebra datum `(H, psi)` in a finite abelian group `A` with bimultiplicative
braiding `c : A x A -> C^*` (`q(a) = c(a, a)`, `b_q(a, b) = c(a, b) c(b, a)`). -/
structure PointedConnectedAlg (A : Type) [CommGroup A] [Fintype A] where
  braidChar : A → A → ℂˣ
  braid_mul_left : ∀ a₁ a₂ b : A, braidChar (a₁ * a₂) b = braidChar a₁ b * braidChar a₂ b
  braid_mul_right : ∀ a b₁ b₂ : A, braidChar a (b₁ * b₂) = braidChar a b₁ * braidChar a b₂
  support : Subgroup A
  cocycle : support → support → ℂˣ
  cocycle_assoc : ∀ x y z : support,
    cocycle x y * cocycle (x * y) z = cocycle y z * cocycle x (y * z)

/-- Opposite-ratio skew pairing `r_P(x, y) = c(x, y) psi(y, x) psi(x, y)^{-1}` on `H =
P.support`. -/
def PointedConnectedAlg.skewPairing {A : Type} [CommGroup A] [Fintype A]
    (P : PointedConnectedAlg A) (x y : P.support) : ℂˣ :=
  P.braidChar x.1 y.1 * P.cocycle y x * (P.cocycle x y)⁻¹

/-- An involutive Davydov-Nikshych orthogonal reflection `sigma in O(A, q)` attached to `P`:
`sigma(a) = a * f(a)` with `r_P(f(a), k) = b_q(a, k)^{-1}` for all `k in H` and `sigma(sigma(a))
= a`. -/
def PointedConnectedAlg.InducesOrderTwoReflection {A : Type} [CommGroup A] [Fintype A]
    (P : PointedConnectedAlg A) : Prop :=
  (∀ a : A, (∀ b : A, P.braidChar a b * P.braidChar b a = 1) → a = 1) ∧
  (∀ x : P.support, (∀ y : P.support, P.skewPairing x y = 1) → x = 1) ∧
  ∃ f : A → P.support,
    (∀ (a : A) (k : P.support),
      P.skewPairing (f a) k = (P.braidChar a k.1 * P.braidChar k.1 a)⁻¹) ∧
    ∀ a : A, a * (f a).1 * (f (a * (f a).1)).1 = a

/-- Diagonal-gauge algebra isomorphism `X_{H, psi} ~= X_{H, psi}^{op}` in `Vec_A^{(1, c)}`. -/
def PointedConnectedAlg.IsGaugeAntiautomorphic {A : Type} [CommGroup A] [Fintype A]
    (P : PointedConnectedAlg A) : Prop :=
  ∃ u : P.support → ℂˣ, ∀ x y : P.support,
    P.cocycle x y = P.braidChar x.1 y.1 * P.cocycle y x * u x * u y * (u (x * y))⁻¹

/-- General categorical foundations in any braided fusion category `B`:
`MoritaEquiv` is an equivalence relation compatible with algebra isomorphism and braided tensor
product `(A, C) |-> A (x)_B C`, making `Mor(B)` an associative unital monoid with unit `1`; every
Azumaya algebra is two-sided Morita-invertible with `[A^{op}] = [A^{revOp}] = [A]^{-1}`; and an
Azumaya algebra satisfies `A (x)_B A ~_M 1` if and only if `A ~_M A^{op}` (equivalently
`A ~_M A^{revOp}`). -/
theorem morita_monoid_and_azumaya_foundations (B : BraidedFusionCat) :
    (∀ A : AlgObj B, MoritaEquiv A A) ∧
    (∀ A C : AlgObj B, MoritaEquiv A C → MoritaEquiv C A) ∧
    (∀ A C D : AlgObj B, MoritaEquiv A C → MoritaEquiv C D → MoritaEquiv A D) ∧
    (∀ A C : AlgObj B, Nonempty (AlgIso A C) → MoritaEquiv A C) ∧
    (∀ A₁ A₂ C₁ C₂ T₁ T₂ : AlgObj B,
      MoritaEquiv A₁ A₂ → MoritaEquiv C₁ C₂ →
      IsTensorAlg A₁ C₁ T₁ → IsTensorAlg A₂ C₂ T₂ → MoritaEquiv T₁ T₂) ∧
    (∀ A U T₁ T₂ : AlgObj B,
      IsUnitAlg U → IsTensorAlg U A T₁ → IsTensorAlg A U T₂ →
      Nonempty (AlgIso T₁ A) ∧ Nonempty (AlgIso T₂ A)) ∧
    (∀ A C D AC CD L R : AlgObj B,
      IsTensorAlg A C AC → IsTensorAlg C D CD →
      IsTensorAlg AC D L → IsTensorAlg A CD R → Nonempty (AlgIso L R)) ∧
    (∀ A : AlgObj B, A.IsAzumaya →
      A.IsMoritaInvertible ∧
      (∀ Aop Arop : AlgObj B, IsOppositeAlg A Aop → IsRevOppositeAlg A Arop →
        MoritaEquiv Aop Arop) ∧
      (∀ T U Aop Arop : AlgObj B,
        IsTensorAlg A A T → IsUnitAlg U → IsOppositeAlg A Aop → IsRevOppositeAlg A Arop →
        (MoritaEquiv T U ↔ MoritaEquiv A Aop) ∧ (MoritaEquiv T U ↔ MoritaEquiv A Arop))) := by
  sorry

/-- Affirmative resolution of Theo Johnson-Freyd's MathOverflow question 382559, realized in the
symmetric braided fusion category `B = Rep_C(K32)` of rank `20` (for the order-`32` Heisenberg
central quotient `K32`): there exists a connected, separable, Azumaya algebra object `X in Alg(B)`
whose Morita equivalence class has exact order `2` (`X (x)_B X ~_M 1` and `X !~_M 1`), such that NO
algebra object `Y ~_M X` (separable or not) is simultaneously connected and isomorphic to its
braided opposite `Y^{op}`, whereas a separable algebra `Z ~_M X` of sharp minimum unit multiplicity
`2` IS isomorphic to `Z^{op}`. -/
theorem mathoverflow_382559 :
    ∃ (B : BraidedFusionCat) (X : AlgObj B),
      B.IsSymmetric ∧ B.rank = 20 ∧
      X.IsConnected ∧ X.IsSeparable ∧ X.IsAzumaya ∧ X.HasMoritaOrderTwo ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y → ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) ∧
      (∃ Z : AlgObj B, MoritaEquiv X Z ∧ Z.IsSeparable ∧ Z.IsAntiautomorphic ∧
        Z.unitMultiplicity = 2) ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y → Y.IsAntiautomorphic → 2 ≤ Y.unitMultiplicity) := by
  sorry

/-- Nondegenerate (modular, non-symmetric) strengthening of MathOverflow 382559 in the Drinfeld
center `Z(Vec_{K32})` of rank `352`: the grade-`1` Azumaya algebra `X` has exact Morita order `2`,
NO algebra `Y ~_M X` (across all `G`-graded Yetter-Drinfeld algebras, separable or not) is
simultaneously connected and isomorphic to either `Y^{op}` or `Y^{revOp}`, and minimal unit
multiplicity `2` is achieved by a separable algebra `Z ~_M X` isomorphic to both `Z^{op}` and
`Z^{revOp}`. -/
theorem modular_mathoverflow_382559 :
    ∃ (B : BraidedFusionCat) (X : AlgObj B),
      B.IsNondegenerate ∧ ¬ B.IsSymmetric ∧ B.rank = 352 ∧
      X.IsConnected ∧ X.IsSeparable ∧ X.IsAzumaya ∧ X.HasMoritaOrderTwo ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y →
        ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
      (∃ Z : AlgObj B, MoritaEquiv X Z ∧ Z.IsSeparable ∧
        Z.IsAntiautomorphic ∧ Z.IsRevAntiautomorphic ∧ Z.unitMultiplicity = 2) ∧
      (∀ Y : AlgObj B, MoritaEquiv X Y →
        (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) → 2 ≤ Y.unitMultiplicity) := by
  sorry

/-- Uniform all-centralizer strengthening on the order-`512` group `K512`, contrasted with the
non-central abelian centralizer phenomenon on `K32`: in `K512`, the central involution lies in
`[C_{K512}(g), C_{K512}(g)]` for EVERY `g in K512`, blocking twisted self-duality of irreducible
`k512SignCocycle|_{C_{K512}(g)}`-representations uniformly across all `512` centralizers and
yielding a nondegenerate `Z(Vec_{K512})` witness, whereas `K32` possesses a non-central element
whose centralizer is abelian of order `16` (so the restricted cocycle admits a twisted self-dual
irreducible representation even though every graded algebra in `Z(Vec_{K32})` is still blocked). -/
theorem k512_uniform_centralizer_strengthening :
    ∃ (_ : Group K512) (_ : Fintype K512) (_ : Group K32) (_ : Fintype K32),
      (∀ p q : K512, p * q = K512.mulOp p q) ∧
      (∀ p q : K32, p * q = HeisenbergQuot.mulOp p q) ∧
      Fintype.card K512 = 512 ∧
      IsSignCocycle k512SignCocycle ∧
      (∀ g : K512, ∃ x y : K512,
        x * g = g * x ∧ y * g = g * y ∧ x * y * x⁻¹ * y⁻¹ = K512.centralInv) ∧
      (∀ (g : K512) (H : Subgroup K512), (∀ h : K512, h ∈ H ↔ h * g = g * h) →
        (∀ R : ProjRep H (fun x y => k512SignCocycle x.1 y.1),
          R.IsIrreducible → ¬ R.IsTwistedSelfDual) ∧
        ¬ IsCoboundary (fun x y : H => k512SignCocycle x.1 y.1)) ∧
      (∃ (hkβ : IsNormTwoCocycle k512SignCocycle) (D : DrinfeldCenterModel K512)
        (R : ProjRep K512 k512SignCocycle) (hR : R.IsNonzero),
        let X := D.gradeOneEndAlg hkβ R hR
        ¬ D.cat.IsSymmetric ∧ X.IsConnected ∧ X.IsSeparable ∧ X.IsAzumaya ∧ X.HasMoritaOrderTwo ∧
        ∀ Y : AlgObj D.cat, MoritaEquiv X Y →
          ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
      (∃ (g₀ : K32) (H₀ : Subgroup K32) (_ : Fintype H₀),
        (∀ h : K32, h ∈ H₀ ↔ h * g₀ = g₀ * h) ∧
        Fintype.card H₀ = 16 ∧ (∀ x y : H₀, x * y = y * x) ∧
        ∃ R₀ : ProjRep H₀ (fun x y => heisenbergSignCocycle 2 x.1 y.1),
          R₀.IsIrreducible ∧ R₀.IsTwistedSelfDual) := by
  sorry

/-- Exact projective-representation criterion in `Rep_C(G)` for any finite group `G` and normalized
sign cocycle `beta in Z^2(G, {+-1})`, together with the twisted Frobenius-Schur sign equivalence
`R.IsTwistedSelfDual <-> R.HasSignedTwistedForm` (`eps in {+1, -1}`): a Morita class `[End_C(R)]`
admits a connected antiautomorphic representative if and only if some irreducible `beta`-projective
representation admits a `chi`-twisted self-duality (equivalently a nondegenerate `eps`-symmetric
`chi`-equivariant bilinear form). -/
theorem rep_connected_antiautomorphic_iff (G : Type) [Group G] [Fintype G] :
    ∃ M : RepModel G,
      M.cat.rank = Nat.card (ConjClasses G) ∧
      ∀ (β : G → G → ℂ) (hβ : IsSignCocycle β) (R : ProjRep G β) (hR : R.IsNonzero),
        (R.IsIrreducible → (R.IsTwistedSelfDual ↔ R.HasSignedTwistedForm)) ∧
        ((∃ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y ∧
            Y.IsConnected ∧ Y.IsAntiautomorphic) ↔
          ∃ S : ProjRep G β, S.IsIrreducible ∧ S.IsTwistedSelfDual) ∧
        (¬ IsCoboundary β → (M.endAlg hβ.1 R hR).HasMoritaOrderTwo) := by
  sorry

/-- General central-commutator obstruction in both `Rep_C(G)` and `Z(Vec_G)`: if `beta` is a
normalized sign cocycle on a finite group `G` and `c in Z(G) cap [G, G]` satisfies `beta(c, *) =
beta(*, c)`, `c^k = 1` for even `k`, and `prod_{j < k} beta(c, c^j) = -1`, then `[beta]` has
exact order `2` in `H^2(G, C^*)` and no Morita representative of `[End_C(R)]` in `Rep_C(G)` is
simultaneously connected and antiautomorphic; if moreover `[G, G] <= <c>`, the same obstruction
(for both `Y^{op}` and `Y^{revOp}`, with sharp lower bound `2 <= Y.unitMultiplicity`) holds in
`Z(Vec_G)`. -/
theorem central_commutator_obstruction (G : Type) [Group G] [Fintype G]
    (β : G → G → ℂ) (hβ : IsSignCocycle β) (c : G) (k : ℕ) (hk : Even k)
    (hcent : ∀ g : G, c * g = g * c) (hβc : ∀ g : G, β c g = β g c)
    (hcomm : ∃ x y : G, x * y * x⁻¹ * y⁻¹ = c) (hpow : c ^ k = 1)
    (hprod : (∏ j ∈ Finset.range k, β c (c ^ j)) = -1) :
    ¬ IsCoboundary β ∧
    (∀ R : ProjRep G β, R.IsIrreducible → ¬ R.IsTwistedSelfDual) ∧
    (∃ M : RepModel G, ∀ (R : ProjRep G β) (hR : R.IsNonzero),
      (M.endAlg hβ.1 R hR).HasMoritaOrderTwo ∧
      ∀ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y →
        ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) ∧
    ((∀ x y : G, ∃ m : ℕ, x * y * x⁻¹ * y⁻¹ = c ^ m) →
      ∃ D : DrinfeldCenterModel G, ∀ (R : ProjRep G β) (hR : R.IsNonzero),
        (D.gradeOneEndAlg hβ.1 R hR).HasMoritaOrderTwo ∧
        (∀ Y : AlgObj D.cat, MoritaEquiv (D.gradeOneEndAlg hβ.1 R hR) Y →
          ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
        (∀ Y : AlgObj D.cat, MoritaEquiv (D.gradeOneEndAlg hβ.1 R hR) Y →
          (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) → 2 ≤ Y.unitMultiplicity)) := by
  sorry

/-- Complete infinite Heisenberg parity dichotomy for `K(k) = HeisenbergQuot k` of order `4 k^3`
across all `k >= 1`: `[beta_k]` always has exact order `2` in `H^2(K(k), C^*)`; for EVERY even `k
>= 2`, the order-`2` Morita class in BOTH `Rep_C(K(k))` and nondegenerate `Z(Vec_{K(k)})` admits
NO connected antiautomorphic (or reverse-antiautomorphic) representative while admitting a
separable antiautomorphic representative of sharp minimum unit multiplicity `2`; whereas for
EVERY odd `k >= 1`, the order-`2` Morita class in BOTH `Rep_C(K(k))` and `Z(Vec_{K(k)})` IS
represented by a `4`-dimensional connected separable Azumaya algebra isomorphic to both `X^{op}`
and `X^{revOp}` coming from a `2`-dimensional real-orthogonal (`chi = 1, eps = +1`) Pauli
representation. -/
theorem heisenberg_family_parity_dichotomy (k : ℕ) (hk : 1 ≤ k) :
    have _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
    ∃ (_ : Group (HeisenbergQuot k)) (_ : Fintype (HeisenbergQuot k)),
      (∀ p q : HeisenbergQuot k, p * q = HeisenbergQuot.mulOp p q) ∧
      Fintype.card (HeisenbergQuot k) = 4 * k ^ 3 ∧
      IsSignCocycle (heisenbergSignCocycle k) ∧
      ¬ IsCoboundary (heisenbergSignCocycle k) ∧
      (Even k →
        ∃ (hβk : IsNormTwoCocycle (heisenbergSignCocycle k))
          (M : RepModel (HeisenbergQuot k)) (D : DrinfeldCenterModel (HeisenbergQuot k))
          (R : ProjRep (HeisenbergQuot k) (heisenbergSignCocycle k)) (hR : R.IsNonzero),
          Module.finrank ℂ R.V = 2 * k ∧ R.IsIrreducible ∧
          let Xr := M.endAlg hβk R hR
          let Xd := D.gradeOneEndAlg hβk R hR
          Xr.IsConnected ∧ Xr.HasMoritaOrderTwo ∧
          (∀ Y : AlgObj M.cat, MoritaEquiv Xr Y → ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) ∧
          (∃ Zr : AlgObj M.cat, MoritaEquiv Xr Zr ∧ Zr.IsSeparable ∧ Zr.IsAntiautomorphic ∧
            Zr.unitMultiplicity = 2) ∧
          ¬ D.cat.IsSymmetric ∧ Xd.IsConnected ∧ Xd.HasMoritaOrderTwo ∧
          (∀ Y : AlgObj D.cat, MoritaEquiv Xd Y →
            ¬ (Y.IsConnected ∧ (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic))) ∧
          (∃ Zd : AlgObj D.cat, MoritaEquiv Xd Zd ∧ Zd.IsSeparable ∧
            Zd.IsAntiautomorphic ∧ Zd.IsRevAntiautomorphic ∧ Zd.unitMultiplicity = 2) ∧
          (∀ Y : AlgObj D.cat, MoritaEquiv Xd Y →
            (Y.IsAntiautomorphic ∨ Y.IsRevAntiautomorphic) → 2 ≤ Y.unitMultiplicity)) ∧
      (Odd k →
        ∃ (hβk : IsNormTwoCocycle (heisenbergSignCocycle k))
          (M : RepModel (HeisenbergQuot k)) (D : DrinfeldCenterModel (HeisenbergQuot k))
          (R : ProjRep (HeisenbergQuot k) (heisenbergSignCocycle k)) (hR : R.IsNonzero),
          Module.finrank ℂ R.V = 2 ∧ R.IsIrreducible ∧ R.HasSignedTwistedForm ∧
          let Xr := M.endAlg hβk R hR
          let Xd := D.gradeOneEndAlg hβk R hR
          Xr.IsConnected ∧ Xr.IsSeparable ∧ Xr.IsAzumaya ∧ Xr.HasMoritaOrderTwo ∧
          Xr.IsAntiautomorphic ∧
          Xd.IsConnected ∧ Xd.IsSeparable ∧ Xd.IsAzumaya ∧ Xd.HasMoritaOrderTwo ∧
          Xd.IsAntiautomorphic ∧ Xd.IsRevAntiautomorphic) := by
  sorry

/-- Sharp minimum group order `|G| = 32` for `Rep_C(G)` matrix Azumaya obstructions: (1) for
every finite group `G` and sign cocycle `beta`, every `beta`-projective representation of
dimension `1` or `2` is automatically twisted self-dual; (2) for every finite group `G` with `4
not | |G|`, `H^2(G, C^*)[2] = 1`; (3) for every finite group `G` of order `|G| < 32` and every
two-torsion cocycle `beta in Z^2(G, C^*)` (`[beta]^2 = 1`), the Morita class `[End_C(R)]` in
`Rep_C(G)` ALWAYS admits a connected, separable, Azumaya representative isomorphic to its braided
opposite, whereas at `|K32| = 32` it fails. -/
theorem sharp_order_32_minimality :
    (∀ (G : Type) [Group G] (β : G → G → ℂ), IsSignCocycle β →
      ∀ R : ProjRep G β, R.IsNonzero → Module.finrank ℂ R.V ≤ 2 → R.IsTwistedSelfDual) ∧
    (∀ (G : Type) [Group G] [Fintype G], ¬ (4 ∣ Fintype.card G) →
      ∀ β : G → G → ℂ, IsTwoTorsionCocycle β → IsCoboundary β) ∧
    (∀ (G : Type) [Group G] [Fintype G], Fintype.card G < 32 →
      ∃ M : RepModel G, ∀ (β : G → G → ℂ) (hβ : IsTwoTorsionCocycle β)
        (R : ProjRep G β) (hR : R.IsNonzero),
        ∃ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y ∧
          Y.IsConnected ∧ Y.IsSeparable ∧ Y.IsAzumaya ∧ Y.IsAntiautomorphic) ∧
    (∃ (iG : Group K32) (iF : Fintype K32)
      (hβ2 : @IsTwoTorsionCocycle K32 iG (heisenbergSignCocycle 2))
      (M : @RepModel K32 iG iF) (R : @ProjRep K32 iG (heisenbergSignCocycle 2))
      (hR : R.IsNonzero),
      @Fintype.card K32 iF = 32 ∧ (M.endAlg hβ2.1 R hR).HasMoritaOrderTwo ∧
      ∀ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ2.1 R hR) Y →
        ¬ (Y.IsConnected ∧ Y.IsAntiautomorphic)) := by
  sorry

/-- Three complementary automatic-antiautomorphicity regimes showing why a nonabelian non-pointed
ambient category is forced: (1) for EVERY finite abelian group `A` and EVERY two-torsion cocycle
`beta in Z^2(A, C^*)`, EVERY connected representative of `[End_C(R)]` in `Rep_C(A)` is
automatically isomorphic to its opposite; (2) in any nondegenerate pointed braided fusion
category `Vec_A^{(1, c)}`, every pointed connected algebra `P` inducing an involutive
Davydov-Nikshych reflection is automatically gauge-antiautomorphic and preserves `q(a) = c(a,
a)`; (3) in the symmetric super-Tannakian category `sVec_C` (of rank `2`, with odd invertible
`pi` satisfying `c_{pi,pi} = -id`), the nontrivial order-`2` Morita class `[Cliff_1]` is
represented by a connected, separable, Azumaya algebra isomorphic to both `Cliff_1^{op}` and
`Cliff_1^{revOp}`. -/
theorem automatic_antiautomorphicity_regimes :
    (∀ (A : Type) [CommGroup A] [Fintype A],
      ∃ M : RepModel A, ∀ (β : A → A → ℂ) (hβ : IsTwoTorsionCocycle β)
        (R : ProjRep A β) (hR : R.IsNonzero),
        (∃ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y ∧
          Y.IsConnected ∧ Y.IsSeparable ∧ Y.IsAzumaya ∧ Y.IsAntiautomorphic) ∧
        (∀ Y : AlgObj M.cat, MoritaEquiv (M.endAlg hβ.1 R hR) Y →
          Y.IsConnected → Y.IsAntiautomorphic)) ∧
    (∀ (A : Type) [CommGroup A] [Fintype A] (P : PointedConnectedAlg A),
      P.InducesOrderTwoReflection →
      P.IsGaugeAntiautomorphic ∧
      ∃ f : A → P.support,
        (∀ (a : A) (k : P.support),
          P.skewPairing (f a) k = (P.braidChar a k.1 * P.braidChar k.1 a)⁻¹) ∧
        (∀ a : A, a * (f a).1 * (f (a * (f a).1)).1 = a) ∧
        (∀ a : A, P.braidChar (a * (f a).1) (a * (f a).1) = P.braidChar a a)) ∧
    (∃ (S : BraidedFusionCat) (C : AlgObj S),
      S.IsSymmetric ∧ S.rank = 2 ∧
      (∃ π : S.Obj, Nonempty (S.Iso (S.tensor π π) S.unit) ∧
        S.braid π π = -S.id (S.tensor π π)) ∧
      C.IsSeparable ∧ C.IsAzumaya ∧ C.HasMoritaOrderTwo ∧ C.IsConnected ∧
      C.IsAntiautomorphic ∧ C.IsRevAntiautomorphic) := by
  sorry

end Mathoverflow382559

end
