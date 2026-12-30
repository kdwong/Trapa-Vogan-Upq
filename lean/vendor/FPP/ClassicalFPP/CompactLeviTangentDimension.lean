import ClassicalFPP.TangentHopfQuotient
import ClassicalFPP.CompactLeviTangentPair
import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.ParabolicLeviReductive

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "r" => Q.restriction
local notation "Z" => (Q.grading : 𝔤)
local notation "v" => P.adjoint.coact Z - Z ⊗ₜ[ℂ] (1 : A)

set_option maxHeartbeats 400000 in
private theorem tangentFunctional_kills_stabilizer
    (D : AlgebraicGroupLieAlgebra ℂ A) (hD : ⁅P.inclusion D, Z⁆ = 0) :
    LinearMap.ker (r).toCoalgHom.toLinearMap ≤ LinearMap.ker (tangentFunctional A D) := by
  let d := tangentFunctional A D
  let a := fun f : Module.Dual ℂ 𝔤 ↦ TensorProduct.lid ℂ A (f.rTensor A v)
  have hpart : LinearMap.tensorComponent d v = 0 := by
    let _ := P.adjoint
    have h1 : d 1 = 0 := by
      change Coalgebra.counit (R := ℂ) (D.val 1) = 0
      rw [D.val.map_one_eq_zero, map_zero]
    rw [map_sub, LinearMap.tensorComponent_tmul, h1, zero_smul, sub_zero]
    exact (P.adjoint_differential D Z).trans hD
  have hd (f : Module.Dual ℂ 𝔤) : d (a f) = 0 := by
    have h : d.comp ((TensorProduct.lid ℂ A).toLinearMap.comp (f.rTensor A)) =
        f.comp (LinearMap.tensorComponent d) := by
      apply TensorProduct.ext'
      intro x y
      change d (f x • y) = f (d y • x)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    exact (LinearMap.congr_fun h v).trans (by rw [LinearMap.comp_apply, hpart, map_zero])
  intro x hx
  apply LinearMap.mem_ker.mpr
  have hk : x ∈ RingHom.ker (r).toAlgHom.toRingHom :=
    LinearMap.mem_ker.mp hx
  rw [Q.restriction_kernel] at hk
  change x ∈ Ideal.span (Set.range a) at hk
  clear hx
  change d x = 0
  induction hk using Submodule.span_induction with
  | mem x hx => obtain ⟨f, rfl⟩ := hx; exact hd f
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul x y hy hy' =>
    have hyr : r y = 0 := show y ∈ RingHom.ker (r).toAlgHom.toRingHom from Q.restriction_kernel.symm ▸ hy
    have hε : Coalgebra.counit (R := ℂ) y = 0 :=
      (CoalgHomClass.counit_comp_apply r y).symm.trans (by rw [hyr, map_zero])
    change d (x * y) = 0
    rw [tangentFunctional_mul, hε, hy', mul_zero, mul_zero, add_zero]

/-- The differentiated compact Levi is the intersection of the ambient compact
Lie algebra with the Levi subalgebra. -/
theorem compactLeviTangent_toSubmodule :
    (Q.compactLeviTangent hC).toSubmodule = Q.compactLeviSubspace := by
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    change ((Q.compactLieAtLeviGroup hC).inclusion D : 𝔤) ∈ Q.l.toSubmodule
    rw [show ((Q.compactLieAtLeviGroup hC).inclusion D : 𝔤) = Q.ambientPair.inclusion D
      from DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D]
    rw [← show (Q.leviPair.inclusion D : 𝔤) = Q.ambientPair.inclusion D from DFunLike.congr_fun Q.levi_inclusion D]
    exact (Q.leviPair.inclusion D).property
  · intro hx
    obtain ⟨D, hD⟩ := P.compactLiePair_full hC x
    have hinc : P.inclusion D = (x : 𝔤) :=
      (DFunLike.congr_fun (P.compactLiePair_inclusion hC) D).symm.trans (congrArg Subtype.val hD)
    have hxL : (x : 𝔤) ∈ Q.l := hx
    have hzero : ⁅Z, (x : 𝔤)⁆ = 0 := Q.mem_levi_iff_grading_lie_eq_zero.mp hxL
    have hcomm : ⁅P.inclusion D, Z⁆ = 0 :=
      (congrArg (fun y : 𝔤 ↦ ⁅y, Z⁆) hinc).trans
        ((lie_skew (x : 𝔤) Z).symm.trans ((congrArg Neg.neg hzero).trans (neg_zero)))
    obtain ⟨E, hE⟩ := exists_tangentFunctional_descend r Q.restriction_surjective D
      (Q.tangentFunctional_kills_stabilizer D hcomm)
    have he : Q.compactInclusion E = D :=
      tangentFunctional_injective ((Q.compact_differential E).trans hE)
    refine ⟨E, ?_⟩
    change (P.compactLiePair hC).inclusion (Q.compactInclusion E) = x
    rw [he, hD]

include hC in
/-- The grading element is the image of a tangent vector of the algebraic compact Levi. -/
theorem exists_compactLeviTangent_grading :
    ∃ D : AlgebraicGroupLieAlgebra ℂ B, Q.ambientPair.inclusion D = (Q.grading : 𝔤) := by
  have hk : (Q.grading : 𝔤) ∈ P.k := by
    obtain ⟨T, hT⟩ := Q.imaginary_compact
    change (Q.grading : 𝔤) ∈ P.kReal.toSubmodule.baseChange ℂ
    rw [hT]
    exact Submodule.tmul_mem_baseChange_of_mem Complex.I T.property
  let x : P.k := ⟨Q.grading, hk⟩
  have hx : x ∈ (Q.compactLeviTangent hC).toSubmodule := by
    rw [Q.compactLeviTangent_toSubmodule hC]
    exact Q.cartan_le_levi Q.grading.property
  obtain ⟨D, hD⟩ := hx
  change (Q.compactLieAtLeviGroup hC).inclusion D = x at hD
  exact ⟨D, (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D).symm.trans
    (congrArg Subtype.val hD)⟩

/-- The dimension of the actual compact tangent quotient is twice the
cohomological induction degree. -/
theorem finrank_compactLeviTangentQuotient :
    Module.finrank ℂ (P.k ⧸ (Q.compactLeviTangent hC).toSubmodule) = 2 * Q.degree := by
  rw [Q.compactLeviTangent_toSubmodule hC]
  exact Q.finrank_compactLeviQuotient

end ClassicalFPP.ProperThetaStableParabolic
