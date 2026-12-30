import ClassicalFPP.DerivationWeightProduct
import ClassicalFPP.LocallyFiniteJordanParts
import ClassicalFPP.InvariantCoefficientDifferentials
import ClassicalFPP.AugmentationCotangent
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import Mathlib.Tactic.Ring

noncomputable section

open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]

theorem iSup_tangentGenEigenspaces_eq_top
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    (⨆ a : ℂ, (lieAction V D).maxGenEigenspace a) = ⊤ := by
  apply iSup_maxGenEigenspace_eq_top_of_locallyFinite
  intro v
  obtain ⟨S, hS, hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem
    (R := ℂ) (C := B) v
  refine ⟨S.toSubmodule, hS, hv, fun x hx ↦ ?_⟩
  letI := S.instComodule
  let y : S := ⟨x, hx⟩
  have e := differential_natural D S.subtype y
  exact e.symm ▸ (lieAction S D y).property

theorem regular_lieAction_eq_derivation (D : AlgebraicGroupLieAlgebra ℂ B) :
    lieAction B D = D.val.toLinearMap := by
  ext b
  exact congrArg (fun F : Derivation ℂ B B ↦ F b)
    (extend_evaluateDerivationAtIdentity ℂ B D.val D.property)

private theorem locallyFiniteNilpotentPart_leibniz (D : Derivation ℂ B B)
    (h : (⨆ a : ℂ, Module.End.maxGenEigenspace D.toLinearMap a) = ⊤) (x y : B) :
    locallyFiniteNilpotentPart D.toLinearMap h (x * y) =
      locallyFiniteNilpotentPart D.toLinearMap h x * y +
        x * locallyFiniteNilpotentPart D.toLinearMap h y := by
  generalize hN : locallyFiniteNilpotentPart D.toLinearMap h = T
  have hx : x ∈ ⨆ a : ℂ, Module.End.maxGenEigenspace D.toLinearMap a := h.symm ▸ Submodule.mem_top
  have hy : y ∈ ⨆ a : ℂ, Module.End.maxGenEigenspace D.toLinearMap a := h.symm ▸ Submodule.mem_top
  revert y
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem b y hy =>
          rw [← hN, locallyFiniteNilpotentPart_apply_of_mem _ h (a + b)
            (product_mem_tangentGenEigenspace D a b hx hy),
            locallyFiniteNilpotentPart_apply_of_mem _ h a hx,
            locallyFiniteNilpotentPart_apply_of_mem _ h b hy]
          exact shift_derivation_mul D a b x y
      | zero => simp
      | add y z _ _ hy hz =>
          simp only [mul_add, map_add, add_mul, hy, hz]
          ring
  | zero => intro y _; simp
  | add x w _ _ hx hw =>
      intro y hy
      simp only [add_mul, map_add, hx y hy, hw y hy]
      ring

theorem evaluate_matrixCoefficient_tangent
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    (D : AlgebraicGroupLieAlgebra ℂ B) (φ : Module.Dual ℂ V) (v : V) :
    tangentFunctional B D (matrixCoefficient (C := B) φ v) = φ (lieAction V D v) := by
  rw [lieAction_apply, TauCeti.Comodule.coactComponent_apply, matrixCoefficient_def]
  generalize TauCeti.Comodule.coact (R := ℂ) (C := B) v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x b => simp [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_eq_mul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The locally nilpotent parts of the actions of one algebraic tangent
element are themselves induced by an algebraic tangent element. -/
theorem exists_tangent_of_nilpotentParts (D : AlgebraicGroupLieAlgebra ℂ B) :
    ∃ N : AlgebraicGroupLieAlgebra ℂ B,
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V],
        lieAction V N = locallyFiniteNilpotentPart (lieAction V D)
          (iSup_tangentGenEigenspaces_eq_top D) := by
  let f : End ℂ B := D.val.toLinearMap
  have hf : (⨆ a : ℂ, f.maxGenEigenspace a) = ⊤ := by
    have h := iSup_tangentGenEigenspaces_eq_top (V := B) D
    rw [regular_lieAction_eq_derivation D] at h
    exact h
  let T := locallyFiniteNilpotentPart f hf
  let ε : B →ₗ[ℂ] ℂ := Coalgebra.counit
  letI := counitAlgebra ℂ B
  let t : Derivation ℂ B ℂ := Derivation.mk' (ε.comp T) fun x y ↦ by
    change ε (T (x * y)) = ε x * ε (T y) + ε y * ε (T x)
    have h := locallyFiniteNilpotentPart_leibniz D.val hf x y
    change T (x * y) = T x * y + x * T y at h
    rw [h, map_add, Bialgebra.counit_mul, Bialgebra.counit_mul,
      mul_comm (ε (T x)) (ε y), add_comm]
  let N := identityDerivationEquivLeftInvariant ℂ B t
  refine ⟨N, fun V _ _ _ ↦ ?_⟩
  ext v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  let c := matrixCoefficientHom (B := B) φ
  have he (w : V) : c (lieAction V D w) = f (c w) := by
    exact (differential_natural D c w).symm.trans
      (LinearMap.congr_fun (regular_lieAction_eq_derivation D) (c w))
  have hn := locallyFiniteNilpotentPart_natural
    (iSup_tangentGenEigenspaces_eq_top (V := V) D) hf c.toLinearMap he v
  have hε (x : B) : tangentFunctional B N x = ε (T x) :=
    counit_extendIdentityDerivation ℂ B t x
  rw [map_sub, ← evaluate_matrixCoefficient_tangent N φ v, hε]
  change ε (T (c.toLinearMap v)) -
    φ (locallyFiniteNilpotentPart (lieAction V D) (iSup_tangentGenEigenspaces_eq_top D) v) = 0
  rw [← hn]
  exact sub_eq_zero.mpr (counit_matrixCoefficient φ _)

/-- A faithful differentiated rational representation detects whether
an algebraic tangent element acts semisimply in all rational modules. -/
theorem tangent_eigenspaces_span_of_detecting_representation
    {W : Type u} [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]
    (hi : Function.Injective (lieAction (B := B) W)) (D : AlgebraicGroupLieAlgebra ℂ B)
    (hD : (⨆ a : ℂ, (lieAction W D).eigenspace a) = ⊤)
    {V : Type u} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V] :
    (⨆ a : ℂ, (lieAction V D).eigenspace a) = ⊤ := by
  obtain ⟨N, hN⟩ := exists_tangent_of_nilpotentParts D
  have hz : lieAction W N = 0 := by
    rw [hN W]
    exact locallyFiniteNilpotentPart_eq_zero_of_eigenspaces _ _ hD
  have hn : N = 0 := hi (hz.trans ((lieAction W).map_zero).symm)
  apply iSup_eigenspaces_eq_top_of_nilpotentPart_eq_zero _
    (iSup_tangentGenEigenspaces_eq_top D)
  rw [← hN V, hn, map_zero]

end ClassicalFPP.RationalComodule
