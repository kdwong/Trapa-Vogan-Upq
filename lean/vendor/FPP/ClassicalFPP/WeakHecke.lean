import SharedGK.Modules.Basic
import ClassicalFPP.CompactHeckeCoefficients
import ClassicalFPP.HeckeOperators

noncomputable section

open WithConv ClassicalFPP.HeckeOperators
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

/-- The multiplication of compact Hecke functionals by regular coefficients. -/
def coefficientMap : ℛ →ₗ[ℂ] C →ₗ[ℂ] ℛ where
  toFun f := (CompactHecke.multiplyCoefficient (f : C⋆)).codRestrict
    (CompactHecke.algebra D).toSubmodule fun a ↦ CompactHecke.multiplyCoefficient_mem D hD hfin a f
  map_add' f g := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply WithConv.ext
    exact LinearMap.ext fun b ↦ rfl
  map_smul' r f := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply WithConv.ext
    exact LinearMap.ext fun b ↦ rfl

local notation "c" => coefficientMap D hD hfin

@[simp] theorem coefficientMap_one (f : ℛ) : c f 1 = f := by
  apply Subtype.ext
  apply WithConv.ext
  exact LinearMap.ext fun b ↦ by simp only [show ((c f 1 : ℛ) : C⋆).ofConv b = (f : C⋆) (1 * b) from rfl, one_mul]

theorem coefficientMap_comp (f : ℛ) (a b : C) : c (c f a) b = c f (a * b) := by
  apply Subtype.ext
  apply WithConv.ext
  apply LinearMap.ext
  intro z
  change (f : C⋆) (a * (b * z)) = (f : C⋆) ((a * b) * z)
  rw [mul_assoc]

theorem coefficientMap_mul (f g : ℛ) (a : C) :
    c (f * g) a = LinearMap.mul' ℂ ℛ (TensorProduct.map (c f) (c g) (Coalgebra.comul (R := ℂ) a)) := by
  let r := Coalgebra.Repr.arbitrary ℂ a
  rw [← r.eq, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
  apply Subtype.ext
  change CompactHecke.multiplyCoefficient ((f : C⋆) * (g : C⋆)) a =
    (CompactHecke.algebra D).toSubmodule.subtype (∑ i ∈ r.index, c f (r.left i) * c g (r.right i))
  rw [map_sum]
  exact CompactHecke.multiplyCoefficient_mul _ _ r

section Enveloping

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates C g)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ρU" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "T" => 𝕌 ⊗[ℂ] ℛ
local notation "F" => tensorOperator (C := C) (U := 𝕌) (R := ℛ) ρU c

private theorem enveloping_coassoc (u : 𝕌) :
    TensorProduct.assoc ℂ 𝕌 C C ((ρU).toLinearMap.rTensor C (ρU u)) =
      (Coalgebra.comul (R := ℂ)).lTensor 𝕌 (ρU u) := by
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  exact TauCeti.Comodule.coassoc_apply u

/-- The range of the ordered action before imposing equality of the two
infinitesimal actions of the compact Lie algebra. -/
def weakAlgebra : NonUnitalSubalgebra ℂ (Module.End ℂ T) :=
  operatorAlgebra (C := C) (U := 𝕌) (R := ℛ) ρU c (enveloping_coassoc P hP)
    (coefficientMap_mul D hD hfin) (coefficientMap_comp D hD hfin)

/-- The ordered tensor realization of the weak Hecke algebra. -/
def ofTensor : T →ₗ[ℂ] weakAlgebra D hD hfin P hP where
  toFun z := ⟨F z, ⟨z, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add F x y)
  map_smul' a x := Subtype.ext (map_smul F a x)

theorem ofTensor_surjective : Function.Surjective (ofTensor D hD hfin P hP) := by
  intro x
  obtain ⟨z, hz⟩ := x.property
  exact ⟨z, Subtype.ext hz⟩

private theorem exists_eval_eq (x : T) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → F x (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t) = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun _ _ ↦ by simp⟩
  | tmul u f =>
    obtain ⟨s, hs⟩ := f.property
    refine ⟨s, fun t ht ↦ ?_⟩
    have hm : f * CompactHecke.localUnit D hD t = f :=
      Subtype.ext (CompactHecke.localUnit_spec D hD t (f : C⋆)
        (fun i hi ↦ hs i (fun h ↦ hi (ht h)))).2
    rw [tensorOperator_tmul, Module.End.mul_apply, leftConvolution_tmul, map_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      coefficientMap_one, LinearMap.flip_apply, LinearMap.mul_apply', hm, leftEnveloping_tmul, mul_one]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    classical
    refine ⟨s ∪ t, fun q h ↦ ?_⟩
    simp only [map_add, LinearMap.add_apply, hs q (Finset.subset_union_left.trans h),
      ht q (Finset.subset_union_right.trans h)]

theorem ofTensor_injective : Function.Injective (ofTensor D hD hfin P hP) := by
  intro x y h
  obtain ⟨s, hs⟩ := exists_eval_eq D hD hfin P hP x
  obtain ⟨t, ht⟩ := exists_eval_eq D hD hfin P hP y
  let e : T := 1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD (s ∪ t)
  have he : F x = F y := congrArg Subtype.val h
  calc
    x = F x e := (hs (s ∪ t) Finset.subset_union_left).symm
    _ = F y e := congrArg (fun f : Module.End ℂ T ↦ f e) he
    _ = y := ht (s ∪ t) Finset.subset_union_right

/-- As a vector space the weak Hecke algebra is the tensor product of the
enveloping algebra and the compact Hecke algebra. -/
def tensorEquiv : T ≃ₗ[ℂ] weakAlgebra D hD hfin P hP :=
  LinearEquiv.ofBijective (ofTensor D hD hfin P hP)
    ⟨ofTensor_injective D hD hfin P hP, ofTensor_surjective D hD hfin P hP⟩

theorem ofTensor_mul (x y : T) :
    ofTensor D hD hfin P hP (F x y) = ofTensor D hD hfin P hP x * ofTensor D hD hfin P hP y := by
  have h := (ofTensor D hD hfin P hP x * ofTensor D hD hfin P hP y).property
  change F x * F y ∈ LinearMap.range F at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨s, hs⟩ := exists_eval_eq D hD hfin P hP z
  obtain ⟨t, ht⟩ := exists_eval_eq D hD hfin P hP y
  let e : T := 1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD (s ∪ t)
  have hzy : z = F x y := calc
    z = F z e := (hs (s ∪ t) Finset.subset_union_left).symm
    _ = F x (F y e) := congrArg (fun f : Module.End ℂ T ↦ f e) hz
    _ = F x y := congrArg (F x) (ht (s ∪ t) Finset.subset_union_right)
  apply Subtype.ext
  change F (F x y) = F x * F y
  exact hzy ▸ hz

theorem exists_right_localUnit (x : weakAlgebra D hD hfin P hP) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      x * ofTensor D hD hfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t) = x := by
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP x
  obtain ⟨s, hs⟩ := exists_eval_eq D hD hfin P hP z
  refine ⟨s, fun t ht ↦ ?_⟩
  rw [← ofTensor_mul, hs t ht]

end Enveloping

end ClassicalFPP.PairHecke
