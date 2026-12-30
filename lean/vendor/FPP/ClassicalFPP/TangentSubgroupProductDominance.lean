import ClassicalFPP.HopfReducednessCharacteristicZero
import ClassicalFPP.InvariantCoefficientDifferentials
import ClassicalFPP.ProductCoordinateTangent
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

noncomputable section

open Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B C : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]

local notation "𝔩" D:arg => AlgebraicGroupLieAlgebra ℂ D
local notation "U" D:arg => UniversalEnvelopingAlgebra ℂ (𝔩 D)
local notation "Conv" D:arg => WithConv (D →ₗ[ℂ] ℂ)
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem counit_regular_convolution (f : Conv A) (a : A) :
    Coalgebra.counit (R := ℂ) (CompactHecke.comoduleAction A f a) = f.ofConv a := by
  have h (x : A ⊗[ℂ] A) :
      Coalgebra.counit (R := ℂ) (LinearMap.tensorComponent f.ofConv x) =
        f.ofConv (TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      simp only [LinearMap.tensorComponent_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, smul_eq_mul, mul_comm]
    | add b c hb hc => simp only [map_add, hb, hc]
  change Coalgebra.counit (R := ℂ)
    (LinearMap.tensorComponent f.ofConv (Coalgebra.comul (R := ℂ) a)) = _
  exact (h (Coalgebra.comul (R := ℂ) a)).trans
    (congrArg f.ofConv (matrixCoefficient_counit_self (R := ℂ) a))

/-- The convolution algebra contains the original invariant tangents
as a Lie algebra of linear functionals. -/
def tangentFunctionalLieHom : (𝔩 A) →ₗ⁅ℂ⁆ Conv A :=
  tangentConvolution

/-- Evaluation at the identity of invariant differential operators,
regarded as a homomorphism into the convolution algebra. -/
def invariantDistributions : U A →ₐ[ℂ] Conv A :=
  UniversalEnvelopingAlgebra.lift ℂ tangentFunctionalLieHom

@[simp] theorem invariantDistributions_ι (D : 𝔩 A) :
    invariantDistributions (UniversalEnvelopingAlgebra.ι ℂ D) =
      toConv (tangentFunctional A D) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ D

private theorem convolution_invariantDistributions :
    (CompactHecke.comoduleAction (C := A) A).comp invariantDistributions =
      invariantDifferentialAction := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro D
  change CompactHecke.comoduleAction A
    (invariantDistributions (UniversalEnvelopingAlgebra.ι ℂ D)) =
      invariantDifferentialAction (UniversalEnvelopingAlgebra.ι ℂ D)
  rw [invariantDistributions_ι, invariantDifferentialAction,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem invariantDistributions_eval (u : U A) (a : A) :
    (invariantDistributions u).ofConv a =
      Coalgebra.counit (R := ℂ) (invariantDifferentialAction u a) := by
  rw [← counit_regular_convolution]
  exact congrArg (fun f : U A →ₐ[ℂ] Module.End ℂ A ↦
    Coalgebra.counit (R := ℂ) (f u a)) convolution_invariantDistributions

theorem invariantDistributions_map (r : A →ₐc[ℂ] B) (u : U B) :
    invariantDistributions (Umap (coordinateTangentMap r) u) =
      CompactHecke.pullback r.toCoalgHom (invariantDistributions u) := by
  have h : (invariantDistributions (A := A)).comp (Umap (coordinateTangentMap r)) =
      (CompactHecke.pullback r.toCoalgHom).comp (invariantDistributions (A := B)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro D
    change invariantDistributions (Umap (coordinateTangentMap r)
      (UniversalEnvelopingAlgebra.ι ℂ D)) =
      CompactHecke.pullback r.toCoalgHom
        (invariantDistributions (UniversalEnvelopingAlgebra.ι ℂ D))
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, invariantDistributions_ι,
      invariantDistributions_ι]
    exact congrArg toConv (coordinateTangentMap_functional r D)
  exact AlgHom.congr_fun h u

/-- The coordinate pullback of multiplication of two affine subgroups. -/
def subgroupProductCoordinate (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C) :
    A →ₐ[ℂ] B ⊗[ℂ] C :=
  (Algebra.TensorProduct.map r.toAlgHom s.toAlgHom).comp (Bialgebra.comulAlgHom ℂ A)

private theorem invariantDistributions_product_eval
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C) (u : U B) (v : U C) (a : A) :
    (invariantDistributions (Umap (coordinateTangentMap r) u *
      Umap (coordinateTangentMap s) v)).ofConv a =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (invariantDistributions u).ofConv
        (invariantDistributions v).ofConv (subgroupProductCoordinate r s a)) := by
  rw [map_mul, invariantDistributions_map, invariantDistributions_map, LinearMap.convMul_def]
  change LinearMap.mul' ℂ ℂ (TensorProduct.map
    ((invariantDistributions u).ofConv.comp r.toAlgHom.toLinearMap)
    ((invariantDistributions v).ofConv.comp s.toAlgHom.toLinearMap)
    (Coalgebra.comul (R := ℂ) a)) = _
  unfold subgroupProductCoordinate
  change _ = LinearMap.mul' ℂ ℂ (TensorProduct.map (invariantDistributions u).ofConv
    (invariantDistributions v).ofConv
    (TensorProduct.map r.toAlgHom.toLinearMap s.toAlgHom.toLinearMap (Coalgebra.comul a)))
  rw [TensorProduct.map_map]

private theorem subgroupEnveloping_mul_surjective
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (hr : Function.Injective (coordinateTangentMap r))
    (hs : Function.Injective (coordinateTangentMap s))
    (hc : IsCompl (coordinateTangentMap r).range.toSubmodule
      (coordinateTangentMap s).range.toSubmodule) :
    Function.Surjective
      ((TensorProduct.lift (LinearMap.mul ℂ (U A))).comp
        (TensorProduct.map (Umap (coordinateTangentMap r)).toLinearMap
          (Umap (coordinateTangentMap s)).toLinearMap)) := by
  let e := LieEquiv.ofInjective (coordinateTangentMap r) hr
  let f := LieEquiv.ofInjective (coordinateTangentMap s) hs
  let E := (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toLinearEquiv
  let F := (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ f).toLinearEquiv
  let P := (TensorProduct.congr E F).trans
    (LieSubalgebra.mulEquiv (coordinateTangentMap r).range (coordinateTangentMap s).range hc)
  have he : (coordinateTangentMap r).range.incl.comp e.toLieHom = coordinateTangentMap r :=
    LieHom.ext fun _ ↦ rfl
  have hf : (coordinateTangentMap s).range.incl.comp f.toLieHom = coordinateTangentMap s :=
    LieHom.ext fun _ ↦ rfl
  have hP : P.toLinearMap = (TensorProduct.lift (LinearMap.mul ℂ (U A))).comp
      (TensorProduct.map (Umap (coordinateTangentMap r)).toLinearMap
        (Umap (coordinateTangentMap s)).toLinearMap) := by
    apply TensorProduct.ext'
    intro u v
    simp only [P, LinearEquiv.trans_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
      LieSubalgebra.mulEquiv_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
      TensorProduct.lift.tmul]
    change Umap _ (Umap e.toLieHom u) * Umap _ (Umap f.toLieHom v) =
      Umap (coordinateTangentMap r) u * Umap (coordinateTangentMap s) v
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, he, hf]
  exact hP ▸ P.surjective

/-- If the tangent images of two closed affine subgroups are
complementary, multiplication has injective coordinate pullback.
The proof uses ordered PBW multiplication and Krull separation at
the identity of the ambient connected group. -/
theorem subgroupProductCoordinate_injective_of_tangent_isCompl
    [Algebra.FiniteType ℂ A] [FiniteDimensional ℂ (hopfAugmentationIdeal ℂ A).Cotangent]
    (hA : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (r : A →ₐc[ℂ] B) (s : A →ₐc[ℂ] C)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    (hc : IsCompl (coordinateTangentMap r).range.toSubmodule
      (coordinateTangentMap s).range.toSubmodule) :
    Function.Injective (subgroupProductCoordinate r s) := by
  letI : IsReduced A := isReduced_hopf_overComplex
  letI : IsDomain A := isDomain_of_connected_reduced_hopf (K := ℂ) hA
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let m := subgroupProductCoordinate r s
  have hinj {R : Type u} [CommRing R] [HopfAlgebra ℂ R]
      (f : A →ₐc[ℂ] R) (hf : Function.Surjective f) :
      Function.Injective (coordinateTangentMap f) := by
    intro D E h
    apply tangentFunctional_injective
    ext b
    obtain ⟨a, rfl⟩ := hf b
    exact (LinearMap.congr_fun (coordinateTangentMap_functional f D) a).symm.trans
      ((congrArg (fun Z ↦ tangentFunctional A Z a) h).trans
        (LinearMap.congr_fun (coordinateTangentMap_functional f E) a))
  have hspan := subgroupEnveloping_mul_surjective r s (hinj r hr) (hinj s hs) hc
  have hvanish (a : A) (ha : m a = 0) (u : U A) : (invariantDistributions u).ofConv a = 0 := by
    obtain ⟨x, rfl⟩ := hspan u
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simpa only [map_add, ofConv_add, LinearMap.add_apply, hx, hy, add_zero]
    | tmul u v =>
      change (invariantDistributions (Umap (coordinateTangentMap r) u *
        Umap (coordinateTangentMap s) v)).ofConv a = 0
      rw [invariantDistributions_product_eval r s u v a, show subgroupProductCoordinate r s a = 0
        from ha, map_zero, map_zero]
  let I : Ideal A :=
    { carrier := { a | ∀ b : A, ∀ u : U A, (invariantDistributions u).ofConv (b * a) = 0 }
      zero_mem' := by simp
      add_mem' := by
        intro a a' ha ha' b u
        rw [mul_add, map_add, ha b u, ha' b u, add_zero]
      smul_mem' := by
        intro c a ha b u
        change (invariantDistributions u).ofConv (b * (c * a)) = 0
        rw [← mul_assoc]
        exact ha (b * c) u }
  have hI : I ≤ hopfAugmentationIdeal ℂ A := by
    intro a ha
    change Coalgebra.counit (R := ℂ) a = 0
    have h := ha (1 : A) (1 : U A)
    rw [one_mul, invariantDistributions_eval, map_one, Module.End.one_apply] at h
    exact h
  have hstable (D : 𝔩 A) (a : A) (ha : a ∈ I) : D.val a ∈ I := by
    intro b u
    have hmul : b * D.val a = D.val (b * a) - D.val b * a := by
      rw [D.val.leibniz]
      change b * D.val a = b * D.val a + a * D.val b - D.val b * a
      rw [mul_comm a (D.val b), add_sub_cancel_right]
    rw [hmul, map_sub, ha (D.val b) u, sub_zero]
    have h := ha b (u * UniversalEnvelopingAlgebra.ι ℂ D)
    rw [invariantDistributions_eval] at h ⊢
    let ρ : U A →ₐ[ℂ] Module.End ℂ A := invariantDifferentialAction
    have hmul := congrArg (fun f : Module.End ℂ A ↦ Coalgebra.counit (R := ℂ) (f (b * a)))
      (ρ.map_mul u (UniversalEnvelopingAlgebra.ι ℂ D))
    have hgen := congrArg (fun z : A ↦ Coalgebra.counit (R := ℂ) (ρ u z))
      (invariantDifferentialAction_ι D (b * a))
    exact (hmul.trans hgen).symm.trans h
  have hzero := invariantDerivationStableIdeal_eq_bot_of_noetherian_domain I hI hstable
  apply (injective_iff_map_eq_zero m).mpr
  intro a ha
  have haI : a ∈ I := fun b u ↦ hvanish (b * a) (by rw [map_mul, ha, mul_zero]) u
  simpa only [hzero, Ideal.mem_bot] using haI

end ClassicalFPP.RationalComodule
