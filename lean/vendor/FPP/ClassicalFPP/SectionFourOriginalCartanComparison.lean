import ClassicalFPP.SectionFourOriginalFullCartan

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "𝔱c" => originalNativeCompactCartan r
local notation "𝔱" => originalNativeFullCartan r

/-- The original inclusion of the compact Cartan into the full Cartan. -/
def originalNativeCompactToFullCartan : 𝔱c →ₗ⁅ℂ⁆ 𝔱 where
  toFun T := ⟨((T.val : (P).k) : g), by
    rw [originalNativeFullCartan_eq_compact]
    exact ⟨T.val, T.property, rfl⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' := Subtype.ext rfl

private theorem compactToFull_bijective :
    Function.Bijective (originalNativeCompactToFullCartan r) := by
  constructor
  · intro T U he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun H : 𝔱 ↦ H.val) he
  · intro H
    have hm : H.val ∈ (originalNativeCompactCartan r).map (P).k.incl :=
      (originalNativeFullCartan_eq_compact r).le H.property
    obtain ⟨T, hT, he⟩ := hm
    exact ⟨⟨T, hT⟩, Subtype.ext he⟩

/-- The full and compact Cartans are identified by their actual original
Lie inclusions, rather than by an independent coordinate isomorphism. -/
def originalNativeCartanEquiv : 𝔱c ≃ₗ⁅ℂ⁆ 𝔱 :=
  LieEquiv.ofBijective (originalNativeCompactToFullCartan r) (compactToFull_bijective r)

theorem originalNativeCartanEquiv_include (T : 𝔱c) :
    (originalNativeCartanEquiv r T).val = ((T.val : (P).k) : g) := rfl

theorem originalNativeCartanEquiv_project (T : 𝔱) :
    (((originalNativeCartanEquiv r).symm T).val : g) = T.val :=
  congrArg Subtype.val ((originalNativeCartanEquiv r).apply_symm_apply T)

theorem originalNativeCartanEquiv_coordinates (T : 𝔱c) :
    originalNativeFullCartanCoordinates r (originalNativeCartanEquiv r T) =
      originalNativeCompactCartanCoordinates r T := by
  have he := originalNativeCompactLieEquiv_coordinates r T.val
  exact congrArg (fun X : LieAlgebra.Symplectic.sp (Fin r) ℂ ↦ X.val.toBlocks₁₁.diag) he

theorem originalNativeFullCartan_compact (T : 𝔱) : T.val ∈ (P).k := by
  have he := originalNativeCartanEquiv_project r T
  exact he ▸ ((originalNativeCartanEquiv r).symm T).val.property

theorem originalNativeFullCartan_theta_fixed (T : 𝔱) :
    (P).theta.toLinearMap.baseChange ℂ T.val = T.val := by
  change complexificationLieEquiv (P).theta T.val = T.val
  exact (cartan_compact_iff_theta_fixed (P) T.val).mp
    (originalNativeFullCartan_compact r T)

/-- The original full-to-compact Cartan projection is the Cartan
involution projection required in the bottom-layer correspondence. -/
theorem originalNativeCartanEquiv_project_eq (T : 𝔱) :
    (((originalNativeCartanEquiv r).symm T).val : g) =
      (1 / 2 : ℂ) • (T.val + (P).theta.toLinearMap.baseChange ℂ T.val) := by
  rw [originalNativeCartanEquiv_project, originalNativeFullCartan_theta_fixed]
  module

abbrev originalNativeCompactCartanParameter (c : Fin r → ℝ) : 𝔱c :=
  ⟨⟨originalNativeParameterElement r c, originalNativeParameterElement_compact r c⟩,
    originalNativeParameterElement_mem_compactCartan r c⟩

theorem originalNativeCartanEquiv_parameter (c : Fin r → ℝ) :
    originalNativeCartanEquiv r (originalNativeCompactCartanParameter r c) =
      ⟨originalNativeParameterElement r c, originalNativeParameterElement_mem_fullCartan r c⟩ :=
  Subtype.ext rfl

end ClassicalFPP.SectionFour
