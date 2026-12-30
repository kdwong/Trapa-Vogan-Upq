import ClassicalFPP.DeterminantDifferential
import ClassicalFPP.WeaklyGoodRealization

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private abbrev component {C V : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup V] [Module ℂ V] (t : C →ₗ[ℂ] ℂ) : V ⊗[ℂ] C →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (t.lTensor V)

private theorem component_map {C D V W : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (r : C →ₗ[ℂ] D) (t : D →ₗ[ℂ] ℂ) (m : V ⊗[ℂ] C) :
    component t (TensorProduct.map f r m) = f (component (t.comp r) m) := by
  have e : (component t).comp (TensorProduct.map f r) = f.comp (component (t.comp r)) := by
    apply TensorProduct.ext'
    intro v c
    simp
  exact LinearMap.congr_fun e m

/-- Differentiating the radical coaction gives the bracket action of the
compact Levi Lie algebra on the nilradical. -/
theorem coactComponent_tangent_radical (D : AlgebraicGroupLieAlgebra ℂ B) :
    letI := Q.radicalCoaction
    TauCeti.Comodule.coactComponent (tangentFunctional B D) =
      Q.radicalAction (Q.parabolicPair.inclusion D) := by
  let _ := Q.radicalCoaction
  let _ := P.adjoint
  let i : Q.u →ₗ[ℂ] 𝔤 := Q.u.incl.toLinearMap
  let r := Q.restriction.toCoalgHom.toLinearMap
  let t := tangentFunctional B D
  have ht : t.comp r = tangentFunctional A (Q.compactInclusion D) :=
    (Q.compact_differential D).symm
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hrad : TensorProduct.map i LinearMap.id (Q.radicalCoaction.coact v) =
      Q.ambientPair.adjoint.coact (i v) := LinearMap.congr_fun Q.radical_adjoint v
  have hres : Q.ambientPair.adjoint.coact (i v) =
      TensorProduct.map LinearMap.id r (P.adjoint.coact (i v)) := by
    rw [Q.ambient_adjoint, TauCeti.Comodule.corestrict_coact_apply]
  calc
    i (TauCeti.Comodule.coactComponent t v) =
        component t (TensorProduct.map i LinearMap.id (Q.radicalCoaction.coact v)) := by
      rw [component_map, LinearMap.comp_id, TauCeti.Comodule.coactComponent_apply]
      rfl
    _ = component t (TensorProduct.map LinearMap.id r (P.adjoint.coact (i v))) := by
      rw [hrad, hres]
    _ = TauCeti.Comodule.coactComponent (tangentFunctional A (Q.compactInclusion D)) (i v) := by
      rw [component_map, LinearMap.id_apply, ht]
      rfl
    _ = i (Q.radicalAction (Q.parabolicPair.inclusion D) v) := by
      rw [P.adjoint_differential]
      change ⁅P.inclusion (Q.compactInclusion D), (v : 𝔤)⁆ =
        ((Q.radicalAction (Q.parabolicPair.inclusion D) v : Q.u) : 𝔤)
      rw [Q.radical_lie]
      have h := congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ 𝔤 ↦ f D)
        (Q.parabolic_inclusion.trans Q.ambient_inclusion)
      exact congrArg (fun x : 𝔤 ↦ ⁅x, (v : 𝔤)⁆) h.symm

/-- Evaluation of the determinant's differential at a compact Levi tangent
agrees with the trace used to normalize parabolic cohomological induction. -/
theorem tangent_determinantCharacter (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B D Q.determinantCharacter =
      LinearMap.trace ℂ Q.u (Q.radicalAction (Q.parabolicPair.inclusion D)) := by
  classical
  let _ := Q.radicalCoaction
  rw [determinantCharacter, tangent_det_coefficientMatrix, Q.coactComponent_tangent_radical]

end ClassicalFPP.ProperThetaStableParabolic
