import ClassicalFPP.EnvelopingCoaction
import ClassicalFPP.RationalComoduleExact

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

open TauCeti.Comodule

variable {B X Y Z : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
  [TauCeti.Comodule ℂ B X] [TauCeti.Comodule ℂ B Y] [TauCeti.Comodule ℂ B Z]

local notation "Hom" => TauCeti.Comodule.Hom ℂ B

/-- Reassociation of the diagonal tensor coaction. -/
def tensorAssocInv :
    letI := tensor ℂ B Y Z
    letI := tensor ℂ B X Y
    letI := tensor ℂ B X (Y ⊗[ℂ] Z)
    letI := tensor ℂ B (X ⊗[ℂ] Y) Z
    Hom (X ⊗[ℂ] (Y ⊗[ℂ] Z)) ((X ⊗[ℂ] Y) ⊗[ℂ] Z) := by
  let _ := tensor ℂ B Y Z
  let _ := tensor ℂ B X Y
  let _ := tensor ℂ B X (Y ⊗[ℂ] Z)
  let _ := tensor ℂ B (X ⊗[ℂ] Y) Z
  let f := (TensorProduct.assoc ℂ X Y Z).symm.toLinearMap
  refine ⟨f, ?_⟩
  apply TensorProduct.ext'
  intro x yz
  have h : ((f.rTensor B).comp (coact (R := ℂ) (C := B))).comp
      (TensorProduct.mk ℂ X (Y ⊗[ℂ] Z) x) =
      ((coact (R := ℂ) (C := B)).comp f).comp (TensorProduct.mk ℂ X (Y ⊗[ℂ] Z) x) := by
    apply TensorProduct.ext'
    intro y z
    simp only [f, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, tensor_coact, tensorCoact_tmul]
    exact tensorCombine_assoc_symm (coact (R := ℂ) (C := B) x)
      (coact (R := ℂ) (C := B) y) (coact (R := ℂ) (C := B) z)
  exact LinearMap.congr_fun h yz

omit [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ B Z] in
/-- Tensoring with a fixed vector of a rational module is equivariant. -/
def insertFixed (x : X) (hx : coact (R := ℂ) (C := B) x = x ⊗ₜ[ℂ] (1 : B)) :
    letI := tensor ℂ B X Y
    Hom Y (X ⊗[ℂ] Y) := by
  let _ := tensor ℂ B X Y
  let f := TensorProduct.mk ℂ X Y x
  refine ⟨f, ?_⟩
  apply LinearMap.ext
  intro y
  change f.rTensor B (coact (R := ℂ) (C := B) y) =
    (tensor ℂ B X Y).coact (x ⊗ₜ[ℂ] y)
  rw [tensor_coact, tensorCoact_tmul, hx]
  generalize coact (R := ℂ) (C := B) y = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v b => simp [f, LinearMap.rTensor_tmul]
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]


omit [AddCommGroup Z] [Module ℂ Z] [TauCeti.Comodule ℂ B Z] in
/-- An equivariant linear map killing a rational submodule descends
equivariantly to the quotient. -/
def liftQuotient (S : TauCeti.Subcomodule ℂ B X) (f : Hom X Y)
    (hf : S.carrier ≤ LinearMap.ker f.toLinearMap) :
    letI := quotient S
    Hom (X ⧸ S.carrier) Y := by
  let _ := quotient S
  let L := S.carrier.liftQ f.toLinearMap hf
  have hL : L.comp S.carrier.mkQ = f.toLinearMap := S.carrier.liftQ_mkQ _ _
  refine ⟨L, ?_⟩
  apply LinearMap.ext
  intro u
  obtain ⟨x, rfl⟩ := S.carrier.mkQ_surjective u
  have hq := (quotientMap S).map_coact_apply x
  change S.carrier.mkQ.rTensor B (coact (R := ℂ) (C := B) x) =
    coact (R := ℂ) (C := B) (S.carrier.mkQ x) at hq
  change L.rTensor B (coact (R := ℂ) (C := B) (S.carrier.mkQ x)) =
    coact (R := ℂ) (C := B) (L (S.carrier.mkQ x))
  rw [← hq, ← LinearMap.rTensor_comp_apply, hL]
  have h := LinearMap.congr_fun hL x
  change L (S.carrier.mkQ x) = f x at h
  rw [h]
  exact f.map_coact_apply x

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.EnvelopingCoaction

open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (d : TauCeti.Comodule ℂ B g) (hd : PreservesBracket d)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Hom" => TauCeti.Comodule.Hom ℂ B

/-- The canonical inclusion of the Lie algebra is equivariant. -/
def generatorHom :
    letI := d
    letI := comodule d hd
    Hom g U := by
  let _ := d
  let _ := comodule d hd
  exact ⟨(ι : g →ₗ⁅ℂ⁆ U).toLinearMap, (algebraMap_comp_ι d hd).symm⟩

private theorem combine_mul (x y : U ⊗[ℂ] B) :
    (LinearMap.mul' ℂ U).rTensor B (tensorCombine (x ⊗ₜ[ℂ] y)) = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, add_mul, hx, hz]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, mul_add, hy, hz]
    | tmul c e =>
      rw [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rfl

/-- Multiplication in the enveloping algebra is a map of rational modules. -/
def multiplication :
    letI := comodule d hd
    letI := tensor ℂ B U U
    Hom (U ⊗[ℂ] U) U := by
  let _ := comodule d hd
  let _ := tensor ℂ B U U
  refine ⟨LinearMap.mul' ℂ U, ?_⟩
  apply TensorProduct.ext'
  intro x y
  change (LinearMap.mul' ℂ U).rTensor B ((tensor ℂ B U U).coact (x ⊗ₜ[ℂ] y)) =
    algebraMap d hd (x * y)
  rw [tensor_coact, tensorCoact_tmul, combine_mul, map_mul]
  rfl


variable {V : Type*} [AddCommGroup V] [Module ℂ V] (e : TauCeti.Comodule ℂ B V)

/-- Left multiplication on the free enveloping module respects the
diagonal coaction. -/
def freeAction :
    letI := comodule d hd
    letI := e
    letI := tensor ℂ B U V
    letI := tensor ℂ B U (U ⊗[ℂ] V)
    Hom (U ⊗[ℂ] (U ⊗[ℂ] V)) (U ⊗[ℂ] V) := by
  let _ := comodule d hd
  let _ := e
  let _ := tensor ℂ B U V
  let _ := tensor ℂ B U U
  let _ := tensor ℂ B (U ⊗[ℂ] U) V
  let _ := tensor ℂ B U (U ⊗[ℂ] V)
  exact (TauCeti.Comodule.Hom.tensorMap (multiplication d hd)
    (TauCeti.Comodule.Hom.id ℂ B V)).comp RationalComodule.tensorAssocInv

theorem freeAction_tmul (a : U) (w : U ⊗[ℂ] V) :
    freeAction d hd e (a ⊗ₜ[ℂ] w) = a • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
  | tmul x v =>
    change (a * x) ⊗ₜ[ℂ] v = a • (x ⊗ₜ[ℂ] v)
    rw [TensorProduct.smul_tmul', smul_eq_mul]

end ClassicalFPP.EnvelopingCoaction
