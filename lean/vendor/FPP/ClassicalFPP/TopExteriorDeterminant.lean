import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

namespace ClassicalFPP

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- The action induced by an endomorphism on the top exterior power is
multiplication by its determinant. -/
theorem topExteriorMap_eq_det (f : Module.End F W) :
    exteriorPower.map (Module.finrank F W) f = f.det • LinearMap.id := by
  classical
  let d := Module.finrank F W
  let b := Module.finBasis F W
  let w := exteriorPower.ιMulti F d b
  have hb : exteriorPower.ιMulti F d = b.det.smulRight w := by
    refine b.ext_alternating fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change (exteriorPower.ιMulti F d) (b ∘ σ) =
      b.det (b ∘ σ) • exteriorPower.ιMulti F d b
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  have hv (v : Fin d → W) : exteriorPower.ιMulti F d v = b.det v • w :=
    DFunLike.congr_fun hb v
  have hd : b.det (f ∘ b) = f.det := by
    rw [← LinearMap.det_toMatrix b f, Module.Basis.det_apply]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have hf (v : Fin d → W) : b.det (f ∘ v) = f.det * b.det v := by
    have he := (b.det.compLinearMap f).eq_smul_basis_det b
    exact (DFunLike.congr_fun he v).trans (congrArg (· * b.det v) hd)
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change exteriorPower.map d f (exteriorPower.ιMulti F d v) =
    f.det • exteriorPower.ιMulti F d v
  rw [exteriorPower.map_apply_ιMulti, hv (f ∘ v), hv v, hf, smul_smul]

end ClassicalFPP

