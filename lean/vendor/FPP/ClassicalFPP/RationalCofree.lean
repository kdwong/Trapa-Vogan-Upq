import ClassicalFPP.RationalTangent
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B H X : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup X] [Module ℂ X]

/-- The cofree rational comodule on a complex vector space. -/
abbrev cofree : TauCeti.Comodule ℂ B (H ⊗[ℂ] B) :=
  letI := TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := H)
  tensor ℂ B H B

theorem cofree_coact (z : H ⊗[ℂ] B) :
    (cofree (B := B) (H := H)).coact z =
      (TensorProduct.assoc ℂ H B B).symm ((Coalgebra.comul (R := ℂ)).lTensor H z) := by
  let _ := TauCeti.Comodule.trivial (R := ℂ) (C := B) (M := H)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul h b =>
    rw [cofree, tensor_coact, tensorCoact_tmul, trivial_coact_apply, instSelf_coact,
      LinearMap.lTensor_tmul]
    generalize Coalgebra.comul (R := ℂ) b = d
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul a d => simp

/-- Projection from the cofree comodule by the coalgebra counit. -/
abbrev cofreeCounit : H ⊗[ℂ] B →ₗ[ℂ] H :=
  LinearMap.tensorComponent (Coalgebra.counit (R := ℂ))

theorem cofreeCounit_coact (z : H ⊗[ℂ] B) :
    (cofreeCounit (B := B) (H := H)).rTensor B ((cofree (B := B) (H := H)).coact z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul h b =>
    rw [cofree_coact, LinearMap.lTensor_tmul]
    let F := (TensorProduct.mk ℂ H B h).comp
      ((TensorProduct.lid ℂ B).toLinearMap.comp ((Coalgebra.counit (R := ℂ) (A := B)).rTensor B))
    have he : (cofreeCounit (B := B) (H := H)).rTensor B ∘ₗ
        (TensorProduct.assoc ℂ H B B).symm.toLinearMap ∘ₗ
          TensorProduct.mk ℂ H (B ⊗[ℂ] B) h = F := by
      apply TensorProduct.ext'
      intro x y
      simp [F, LinearMap.tensorComponent_tmul, TensorProduct.smul_tmul]
    change ((cofreeCounit (B := B) (H := H)).rTensor B ∘ₗ
      (TensorProduct.assoc ℂ H B B).symm.toLinearMap ∘ₗ
        TensorProduct.mk ℂ H (B ⊗[ℂ] B) h) (Coalgebra.comul b) = _
    rw [he]
    simp [F, Coalgebra.rTensor_counit_comul]

variable [TauCeti.Comodule ℂ B X]

/-- The unique rational map to the cofree comodule with the prescribed counit. -/
def cofreeLift (f : X →ₗ[ℂ] H) :
    letI := cofree (B := B) (H := H)
    Hom ℂ B X (H ⊗[ℂ] B) := by
  let _ := cofree (B := B) (H := H)
  refine ⟨(f.rTensor B).comp (coact (C := B)), ?_⟩
  apply LinearMap.ext
  intro x
  change ((f.rTensor B).comp (coact (C := B) (M := X))).rTensor B (coact (C := B) x) =
    (cofree (B := B) (H := H)).coact (f.rTensor B (coact (C := B) x))
  rw [LinearMap.rTensor_comp_apply, cofree_coact]
  have he (z : X ⊗[ℂ] B) :
      (Coalgebra.comul (R := ℂ)).lTensor H (f.rTensor B z) =
        f.rTensor (B ⊗[ℂ] B) ((Coalgebra.comul (R := ℂ)).lTensor X z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x b => simp
  rw [he, ← coassoc_apply]
  apply (TensorProduct.assoc ℂ H B B).injective
  rw [LinearEquiv.apply_symm_apply]
  generalize (coact (R := ℂ) (C := B) (M := X)).rTensor B (coact (C := B) x) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u b =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
    | tmul x a => simp

theorem cofreeLift_counit (f : X →ₗ[ℂ] H) (x : X) :
    letI := cofree (B := B) (H := H)
    cofreeCounit ((cofreeLift (B := B) f) x) = f x := by
  let _ := cofree (B := B) (H := H)
  change (cofreeCounit (B := B)) (f.rTensor B (coact (C := B) x)) = _
  unfold cofreeCounit
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id, counit_component]

theorem cofreeLift_unique :
    letI := cofree (B := B) (H := H)
    ∀ F : Hom ℂ B X (H ⊗[ℂ] B), cofreeLift (cofreeCounit.comp F.toLinearMap) = F := by
  let _ := cofree (B := B) (H := H)
  intro F
  apply DFunLike.ext
  intro x
  change ((cofreeCounit.comp F.toLinearMap).rTensor B) (coact (C := B) x) = F x
  have h := F.map_coact_apply x
  change F.toLinearMap.rTensor B (coact (C := B) x) =
    (cofree (B := B) (H := H)).coact (F x) at h
  rw [LinearMap.rTensor_comp_apply, h, cofreeCounit_coact]

end ClassicalFPP.RationalComodule

