import ClassicalFPP.ParabolicLeviParameter
import Mathlib.LinearAlgebra.Basis.Basic

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g f

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  {F : Type f} [AddCommGroup F] [Module ℂ F]
  (d : Q.l →ₗ⁅ℂ⁆ Module.End ℂ F)

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

/-- The joint eigenspace for a linear character of the Levi center. -/
def leviCenterWeightSpace (η : Module.Dual ℂ Q.leviCenter) : Submodule ℂ F :=
  ⨅ z : Q.leviCenter, (d (z : Q.l) - η z • LinearMap.id).ker

theorem mem_leviCenterWeightSpace (η : Module.Dual ℂ Q.leviCenter) (x : F) :
    x ∈ Q.leviCenterWeightSpace d η ↔ ∀ z : Q.leviCenter, d (z : Q.l) x = η z • x := by
  simp only [leviCenterWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

theorem leviCenterWeightSpace_stable (η : Module.Dual ℂ Q.leviCenter) (Y : Q.l)
    (x : F) (hx : x ∈ Q.leviCenterWeightSpace d η) : d Y x ∈ Q.leviCenterWeightSpace d η := by
  rw [Q.mem_leviCenterWeightSpace] at hx ⊢
  intro z
  have hz : ⁅Y, (z : Q.l)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℂ Q.l Q.l (z : Q.l)).mp z.property Y
  have hc := congrArg d hz
  rw [LieHom.map_lie, map_zero, Ring.lie_def, sub_eq_zero] at hc
  symm
  calc η z • d Y x = d Y (d (z : Q.l) x) := by rw [hx z, map_smul]
    _ = d (z : Q.l) (d Y x) := DFunLike.congr_fun hc x

/-- The Levi action restricted to a central weight space. -/
def leviCenterWeightAction (η : Module.Dual ℂ Q.leviCenter) :
    Q.l →ₗ⁅ℂ⁆ Module.End ℂ (Q.leviCenterWeightSpace d η) where
  toFun Y := (d Y).restrict (Q.leviCenterWeightSpace_stable d η Y)
  map_add' Y Z := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_add d Y Z) x.val
  map_smul' r Y := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_smul d r Y) x.val
  map_lie' {Y Z} := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (d.map_lie Y Z) x.val

@[simp] theorem leviCenterWeightAction_val (η : Module.Dual ℂ Q.leviCenter) (Y : Q.l)
    (x : Q.leviCenterWeightSpace d η) :
    (Q.leviCenterWeightAction d η Y x : F) = d Y x.val := rfl

/-- Restrict a Cartan weight to the central summand of the Levi. -/
def leviCenterWeight (ν : Module.Dual ℂ Q.C.h) : Module.Dual ℂ Q.leviCenter :=
  ν.comp Q.leviCenterCartanInclusion

section Basis

variable {I : Type*} [Fintype I] (M : Module.Basis I ℂ F)
  (μ : I → Module.Dual ℂ Q.C.h)

omit [Fintype I] in
private theorem basisVector_center
    (hM : ∀ (i : I) (x : Q.C.h), d (j x) (M i) = μ i x • M i) (i : I) (z : Q.leviCenter) :
    d (z : Q.l) (M i) = Q.leviCenterWeight (μ i) z • M i := by
  have he := hM i (Q.leviCenterCartanInclusion z)
  change d (z : Q.l) (M i) = μ i (Q.leviCenterCartanInclusion z) • M i at he
  exact he

omit [Fintype I] in
private theorem coordinate_has_central_weight
    (hM : ∀ (i : I) (x : Q.C.h), d (j x) (M i) = μ i x • M i) (η : Module.Dual ℂ Q.leviCenter)
    (x : Q.leviCenterWeightSpace d η) (i : I) (hi : M.repr x.val i ≠ 0) :
    Q.leviCenterWeight (μ i) = η := by
  classical
  ext z
  have he : (M.coord i).comp (d (z : Q.l)) = Q.leviCenterWeight (μ i) z • M.coord i := by
    apply M.ext
    intro k
    change M.coord i (d (z : Q.l) (M k)) = _
    rw [Q.basisVector_center d M μ hM, map_smul, LinearMap.smul_apply]
    by_cases hij : i = k
    · subst k
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]
  have hval := DFunLike.congr_fun he x.val
  change M.coord i (d (z : Q.l) x.val) = Q.leviCenterWeight (μ i) z * M.repr x.val i at hval
  rw [(Q.mem_leviCenterWeightSpace d η x.val).mp x.property z, map_smul,
    Module.Basis.coord_apply, smul_eq_mul] at hval
  exact (mul_right_cancel₀ hi hval).symm

/-- The basis of a central weight space consists of precisely the original
Cartan weight vectors with the specified restriction to the center. -/
theorem exists_leviCenterWeightSpace_basis
    (hM : ∀ (i : I) (x : Q.C.h), d (j x) (M i) = μ i x • M i) (η : Module.Dual ℂ Q.leviCenter) :
    ∃ Mη : Module.Basis {i : I // Q.leviCenterWeight (μ i) = η} ℂ (Q.leviCenterWeightSpace d η),
      ∀ i, (Mη i : F) = M i.val := by
  classical
  let J := {i : I // Q.leviCenterWeight (μ i) = η}
  let v (i : J) := M i.val
  let W := Submodule.span ℂ (Set.range v)
  have hW : W = Q.leviCenterWeightSpace d η := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      apply (Q.mem_leviCenterWeightSpace d η _).mpr
      intro z
      change d (z : Q.l) (M i.val) = η z • M i.val
      rw [Q.basisVector_center d M μ hM, i.property]
    · intro x hx
      rw [← M.sum_repr x]
      apply Submodule.sum_mem _
      intro i _
      by_cases hi : M.repr x i = 0
      · simp [hi]
      · apply Submodule.smul_mem _ _
        apply Submodule.subset_span
        exact ⟨⟨i, Q.coordinate_has_central_weight d M μ hM η ⟨x, hx⟩ i hi⟩, rfl⟩
  have hli : LinearIndependent ℂ v := M.linearIndependent.comp (fun i : J ↦ i.val) Subtype.val_injective
  have hB : ∃ Mη : Module.Basis J ℂ W, ∀ i, (Mη i : F) = M i.val :=
    ⟨Module.Basis.span hli, fun i ↦ Module.Basis.coe_span_apply hli i⟩
  rwa [hW] at hB

end Basis

end ClassicalFPP.ProperThetaStableParabolic
