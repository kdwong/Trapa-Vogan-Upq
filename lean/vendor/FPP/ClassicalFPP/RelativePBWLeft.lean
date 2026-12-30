import ClassicalFPP.LowestWeightCentralCharacter
import ClassicalFPP.RelativePBWCoordinates

noncomputable section

namespace ClassicalFPP

open TauCeti.UniversalEnvelopingAlgebra

variable {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
  (H : LieSubalgebra ℂ g) {P : Submodule ℂ g}
  (hP : IsCompl P H.toSubmodule) (b : Module.Basis I ℂ P) (e : Module.Basis J ℂ H)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ H.incl

private def antipodeEquiv (L : Type*) [LieRing L] [LieAlgebra ℂ L] : U L ≃ₗ[ℂ] U L where
  toLinearMap := envelopingAntipode
  invFun := envelopingAntipode
  left_inv := envelopingAntipode_involutive
  right_inv := envelopingAntipode_involutive

/-- Relative Poincaré–Birkhoff–Witt coordinates with the subalgebra factor on the left. -/
def relativeLeftPBWCoordinates : U g ≃ₗ[ℂ] ((I →₀ ℕ) →₀ U H) :=
  (antipodeEquiv g).trans ((relativePBWCoordinates H hP b e).trans
    (Finsupp.mapRange.linearEquiv (antipodeEquiv H)))

@[simp] theorem relativeLeftPBWCoordinates_factor (a : I →₀ ℕ) (v : U H) :
    relativeLeftPBWCoordinates H hP b e (inc v * envelopingAntipode (complementPBWMonomial b a)) =
      Finsupp.single a v := by
  change Finsupp.mapRange.linearEquiv (antipodeEquiv H)
    (relativePBWCoordinates H hP b e (envelopingAntipode
      (inc v * envelopingAntipode (complementPBWMonomial b a)))) = _
  rw [envelopingAntipode_mul, envelopingAntipode_involutive, envelopingAntipode_natural,
    relativePBWCoordinates_factor, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  exact congrArg (Finsupp.single a) (envelopingAntipode_involutive v)

/-- Left multiplication by the subalgebra acts by left multiplication on each coefficient. -/
theorem relativeLeftPBWCoordinates_left_mul (u : U g) (v : U H) :
    relativeLeftPBWCoordinates H hP b e (inc v * u) =
      Finsupp.mapRange (fun z ↦ v * z) (mul_zero _) (relativeLeftPBWCoordinates H hP b e u) := by
  ext a
  change envelopingAntipode
      (relativePBWCoordinates H hP b e (envelopingAntipode (inc v * u)) a) =
    v * envelopingAntipode (relativePBWCoordinates H hP b e (envelopingAntipode u) a)
  rw [envelopingAntipode_mul, envelopingAntipode_natural, relativePBWCoordinates_right_mul,
    Finsupp.mapRange_apply, envelopingAntipode_mul, envelopingAntipode_involutive]

/-- The enveloping algebra is free as a left module over the enveloping algebra
of any Lie subalgebra. -/
theorem enveloping_free_on_left :
    letI := Module.compHom (U g) (inc).toRingHom
    Module.Free (U H) (U g) := by
  classical
  letI := Module.compHom (U g) (inc).toRingHom
  obtain ⟨N, hN⟩ := H.toSubmodule.exists_isCompl
  let α := Module.Free.ChooseBasisIndex ℂ N
  let β := Module.Free.ChooseBasisIndex ℂ H
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder β := IsWellOrder.linearOrder WellOrderingRel
  let bN := Module.Free.chooseBasis ℂ N
  let bH := Module.Free.chooseBasis ℂ H
  let E := relativeLeftPBWCoordinates H hN.symm bN bH
  let F : U g ≃ₗ[U H] ((α →₀ ℕ) →₀ U H) :=
    { toEquiv := E.toEquiv
      map_add' := E.map_add
      map_smul' := by
        intro c u
        change E (inc c * u) = c • E u
        rw [relativeLeftPBWCoordinates_left_mul H hN.symm bN bH]
        ext i
        rfl }
  exact Module.Free.of_basis (Finsupp.basisSingleOne.map F.symm)

end ClassicalFPP
