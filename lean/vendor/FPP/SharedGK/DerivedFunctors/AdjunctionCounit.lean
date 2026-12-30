import SharedGK.Modules.Basic
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Evaluation under the canonical isomorphism of right adjoints. -/

noncomputable section
open CategoryTheory
namespace ClassicalFPP.ABPTV

variable {C D : Type*} [Category* C] [Category* D] {L L' : D ⥤ C} {R R' : C ⥤ D}

/-- For two naturally isomorphic left adjoints, the canonical isomorphism of
their right adjoints identifies the counits by the inverse isomorphism. -/
theorem rightComparison_counit (a : L ⊣ R) (b : L' ⊣ R') (e : L ≅ L') (X : C) :
    L'.map ((Adjunction.rightAdjointUniq (a.ofNatIsoLeft e) b).hom.app X) ≫
      b.counit.app X = e.inv.app (R.obj X) ≫ a.counit.app X := by
  have hc := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (a.ofNatIsoLeft e) b X
  rw [← Adjunction.homEquiv_symm_id _ X, Adjunction.homEquiv_ofNatIsoLeft_symm_apply] at hc
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_symm_id] at hc
  exact hc

end ClassicalFPP.ABPTV
