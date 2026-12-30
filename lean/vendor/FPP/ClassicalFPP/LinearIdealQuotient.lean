import SharedGK.Modules.Basic
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

namespace ClassicalFPP.LinearIdealQuotient

variable {A : Type*} [NonUnitalRing A] [Module ℂ A]
  (I : TwoSidedIdeal A) (hI : ∀ (a : ℂ) x, x ∈ I → a • x ∈ I)

/-- The quotient of a nonunital complex algebra by a scalar-stable two-sided ideal. -/
def Carrier (_ : ∀ (a : ℂ) x, x ∈ I → a • x ∈ I) := I.ringCon.Quotient

instance : NonUnitalRing (Carrier I hI) := inferInstanceAs (NonUnitalRing I.ringCon.Quotient)

private def project (x : A) : Carrier I hI := I.ringCon.toQuotient x

private theorem project_surjective : Function.Surjective (project I hI) :=
  Quotient.mk''_surjective

instance : SMul ℂ (Carrier I hI) :=
  ⟨I.ringCon.smulAux fun a x y h ↦ (I.rel_iff _ _).2 (by
    rw [← smul_sub]
    exact hI a _ ((I.rel_iff _ _).1 h))⟩

instance : Module ℂ (Carrier I hI) :=
  Function.Surjective.module ℂ
    { toFun := project I hI, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (project_surjective I hI) (fun _ _ ↦ rfl)

instance [IsScalarTower ℂ A A] : IsScalarTower ℂ (Carrier I hI) (Carrier I hI) where
  smul_assoc r x y := by
    obtain ⟨x, rfl⟩ := project_surjective I hI x
    obtain ⟨y, rfl⟩ := project_surjective I hI y
    exact congrArg (project I hI) (smul_mul_assoc r x y)

instance [SMulCommClass ℂ A A] : SMulCommClass ℂ (Carrier I hI) (Carrier I hI) where
  smul_comm r x y := by
    obtain ⟨x, rfl⟩ := project_surjective I hI x
    obtain ⟨y, rfl⟩ := project_surjective I hI y
    exact congrArg (project I hI) (mul_smul_comm r x y).symm

/-- The quotient map as a nonunital algebra homomorphism. -/
def mk : A →ₙₐ[ℂ] Carrier I hI where
  toFun := project I hI
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl

theorem mk_surjective : Function.Surjective (mk I hI) := project_surjective I hI

@[simp] theorem mk_eq_zero (x : A) : mk I hI x = 0 ↔ x ∈ I := by
  change (x : I.ringCon.Quotient) = (↑(0 : A) : I.ringCon.Quotient) ↔ _
  rw [RingCon.eq, I.rel_iff, sub_zero]

/-- A linear map vanishing on a scalar-stable ideal descends to the quotient. -/
def liftLinear {B : Type*} [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (hf : ∀ x ∈ I, f x = 0) : Carrier I hI →ₗ[ℂ] B where
  toFun := Quotient.lift f (fun x y h ↦ sub_eq_zero.mp (by
    rw [← map_sub]
    exact hf _ ((I.rel_iff _ _).mp h)))
  map_add' x y := by
    obtain ⟨x, rfl⟩ := mk_surjective I hI x
    obtain ⟨y, rfl⟩ := mk_surjective I hI y
    exact map_add f x y
  map_smul' a x := by
    obtain ⟨x, rfl⟩ := mk_surjective I hI x
    exact map_smul f a x

@[simp] theorem liftLinear_mk {B : Type*} [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (hf : ∀ x ∈ I, f x = 0) (x : A) :
    liftLinear I hI f hf (mk I hI x) = f x := rfl

/-- A nonunital algebra homomorphism vanishing on the ideal descends to the quotient. -/
def lift {B : Type*} [NonUnitalRing B] [Module ℂ B]
    (f : A →ₙₐ[ℂ] B) (hf : ∀ x ∈ I, f x = 0) : Carrier I hI →ₙₐ[ℂ] B := by
  let F : A →ₗ[ℂ] B := { toFun := f, map_add' := map_add f, map_smul' := map_smul f }
  let Q := liftLinear I hI F hf
  refine
    { toFun := Q
      map_zero' := map_zero Q
      map_add' := map_add Q
      map_smul' := map_smul Q
      map_mul' := ?_ }
  intro x y
  obtain ⟨x, rfl⟩ := mk_surjective I hI x
  obtain ⟨y, rfl⟩ := mk_surjective I hI y
  exact map_mul f x y

@[simp] theorem lift_mk {B : Type*} [NonUnitalRing B] [Module ℂ B]
    (f : A →ₙₐ[ℂ] B) (hf : ∀ x ∈ I, f x = 0) (x : A) :
    lift I hI f hf (mk I hI x) = f x := rfl

end ClassicalFPP.LinearIdealQuotient

