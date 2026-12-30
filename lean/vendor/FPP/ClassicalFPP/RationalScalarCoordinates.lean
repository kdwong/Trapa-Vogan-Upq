import SharedGK.Modules.Basic
import ClassicalFPP.RationalTangent
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open TauCeti.Comodule Module Module.End

namespace ClassicalFPP.RationalComodule

variable {B V W J : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W]

/-- A rational representation is spanned by infinitesimal eigenvectors if
a separating family of linear maps is scalar at that tangent vector. -/
theorem eigenspaces_eq_top_of_scalar_coordinates
    (t : AlgebraicGroupLieAlgebra ℂ B)
    (F : V →ₗ[ℂ] (J → W)) (hF : Function.Injective F) (w : J → ℂ)
    (h : ∀ v j, F (coactComponent (tangentFunctional B t) v) j = w j • F v j) :
    let A : Module.End ℂ V := coactComponent (tangentFunctional B t)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ := by
  let A : Module.End ℂ V := coactComponent (tangentFunctional B t)
  apply top_unique
  intro v _
  obtain ⟨S, hS, hv⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := B) v
  let _ : Module.Finite ℂ S := hS
  let _ := S.instComodule
  let AS : Module.End ℂ S := coactComponent (tangentFunctional B t)
  let i := S.subtype
  have hi (x : S) : A (i x) = i (AS x) := differential_natural t i x
  have hAS (x : S) (j : J) : F (i (AS x)) j = w j • F (i x) j := by
    rw [← hi]
    exact h (i x) j
  have hp (z : ℂ) (x : S) (j : J) (n : ℕ) :
      F (i (((AS - z • 1)^n) x)) j = (w j - z)^n • F (i x) j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, map_sub, Pi.sub_apply, map_smul, map_smul,
        Pi.smul_apply, hAS, ih, pow_succ', ← smul_smul, ← sub_smul]
  have hs (z : ℂ) : AS.maxGenEigenspace z ≤ AS.eigenspace z := by
    intro x hx
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace AS z x).mp hx
    apply mem_eigenspace_iff.mpr
    apply Subtype.ext
    apply hF
    funext j
    change F (i (AS x)) j = F (i (z • x)) j
    rw [hAS, map_smul, map_smul, Pi.smul_apply]
    by_cases hj : w j = z
    · rw [hj]
    · have hz := hp z x j n
      rw [hn, map_zero, map_zero, Pi.zero_apply] at hz
      have hx₀ : F (i x) j = 0 :=
        (smul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hj))
      rw [hx₀, smul_zero, smul_zero]
  have hfull : (⨆ z : ℂ, AS.eigenspace z) = ⊤ := by
    apply top_unique
    rw [← AS.iSup_maxGenEigenspace_eq_top]
    exact iSup_mono hs
  have he : (⨆ z : ℂ, AS.eigenspace z) ≤ (⨆ z : ℂ, A.eigenspace z).comap i.toLinearMap := by
    apply iSup_le
    intro z x hx
    apply Submodule.mem_iSup_of_mem z
    exact mem_eigenspace_iff.mpr
      ((hi x).trans ((congrArg i (mem_eigenspace_iff.mp hx)).trans (map_smul i.toLinearMap z x)))
  exact he (x := ⟨v, hv⟩) (hfull.symm ▸ Submodule.mem_top)

end ClassicalFPP.RationalComodule

