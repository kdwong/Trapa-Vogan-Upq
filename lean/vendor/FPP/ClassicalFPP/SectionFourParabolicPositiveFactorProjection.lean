import ClassicalFPP.SectionFourParabolicCartanProjectionTransport

/-! Positive Levi root spaces are preserved by Cartan-equivariant linear maps. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "G" => ℂ ⊗[ℝ] g₀
local notation "h" => Q.C.h
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "𝔫" => positiveRootSubalgebra (h) Q.C.positiveElement

private theorem positive_weight_re {χ : Module.Dual ℂ (h)} {x : G}
    (hx : x ≠ 0) (hxr : x ∈ rootSpace (h) χ) (hxp : x ∈ (𝔫)) :
    0 < (χ Q.C.positiveElement).re := by
  by_contra hn
  let F : Module.Dual ℂ (h) → LieSubmodule ℂ (h) G := fun α ↦ rootSpace (h) α
  let S : Set (Module.Dual ℂ (h)) := {α | 0 < (α Q.C.positiveElement).re}
  have hi : iSupIndep F :=
    (iSupIndep_genWeightSpace (M := G) (L := h) (R := ℂ)).comp
      (fun α β he ↦ DFunLike.coe_injective he)
  have hd : Disjoint (F χ).toSubmodule (⨆ α ∈ S, F α).toSubmodule :=
    LieSubmodule.disjoint_toSubmodule.mpr
      (hi.disjoint_biSup (x := χ) (y := S) (show χ ∉ S from hn))
  exact hx (Submodule.disjoint_def.mp hd x hxr hxp)

/-- A linear endomorphism commuting with the actual full Cartan action
preserves the positive root subalgebra of the same Levi. -/
theorem leviPositiveRootSubalgebra_preserved_by_cartan_map
    (f : Q.l →ₗ[ℂ] Q.l)
    (hf : ∀ (H : h) (x : Q.l), f ⁅(j) H, x⁆ = ⁅(j) H, f x⁆)
    (x : Q.leviPositiveRootSubalgebra) : f (x : Q.l) ∈ Q.leviPositiveRootSubalgebra := by
  letI : LieRingModule (h) Q.l := LieRingModule.compLieHom Q.l (j)
  letI : LieModule ℂ (h) Q.l := LieModule.compLieHom Q.l (j)
  let I : Q.l →ₗ⁅ℂ,h⁆ G :=
    { toLinearMap := Q.l.incl.toLinearMap
      map_lie' := fun {_ _} ↦ rfl }
  let F : Q.l →ₗ⁅ℂ,h⁆ G :=
    { toLinearMap := Q.l.incl.toLinearMap.comp f
      map_lie' := fun {H y} ↦ congrArg Subtype.val (hf H y) }
  let S : LieSubmodule ℂ (h) Q.l :=
    (⨆ χ : Module.Dual ℂ (h), ⨆ (_ : 0 < (χ Q.C.positiveElement).re),
      rootSpace (h) χ).comap I
  let R := (𝔫).toSubmodule.comap F.toLinearMap
  have hle : S.toSubmodule ≤ R := by
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := S)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ y hy ↦ ?_
    by_cases hy0 : y = 0
    · rw [hy0]
      exact R.zero_mem
    have hir : I y ∈ rootSpace (h) χ :=
      (map_genWeightSpace_le I) (LieSubmodule.mem_map_of_mem hy.2)
    have hfr : F y ∈ rootSpace (h) χ :=
      (map_genWeightSpace_le F) (LieSubmodule.mem_map_of_mem hy.2)
    have hp := positive_weight_re Q (χ := χ.toLinear)
      (fun he ↦ hy0 (Subtype.ext he)) hir hy.1
    exact LieSubmodule.mem_iSup_of_mem χ.toLinear
      (LieSubmodule.mem_iSup_of_mem hp hfr)
  exact hle (show (x : Q.l) ∈ S from x.property)

end ClassicalFPP.SectionFour
