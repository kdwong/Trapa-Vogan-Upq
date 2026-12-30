import ClassicalFPP.HermitianFormRestriction
import Mathlib.Algebra.Module.Projective

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule WithConv
open scoped ComplexConjugate

namespace ClassicalFPP.Representations.InvariantHermitianForm

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] {γ : PairConjugation P} {X Y : Representations P}

/-- An invariant Hermitian form descends along a surjective pair morphism
whose kernel lies in its radical. If the kernel equals the radical,
the descended form is nondegenerate. -/
theorem exists_descendedForm (H : X.InvariantHermitianForm γ) (q : X ⟶ Y)
    (hq : Function.Surjective (linearMap q))
    (hvanish : ∀ u : X.V, linearMap q u = 0 → ∀ v : X.V, H.toForm u v = 0) :
    ∃ b : Y.InvariantHermitianForm γ,
      (∀ u v, b.toForm (linearMap q u) (linearMap q v) = H.toForm u v) ∧
      ((∀ u : X.V, (∀ v : X.V, H.toForm u v = 0) → linearMap q u = 0) →
        b.toForm.Nondegenerate) := by
  obtain ⟨s, hs⟩ := (linearMap q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let b : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ := (H.toForm.comp s).compl₂ s
  have hs' (v : Y.V) : linearMap q (s v) = v := LinearMap.congr_fun hs v
  have hleft (v w : X.V) : H.toForm (s (linearMap q v)) w = H.toForm v w := by
    have hk : linearMap q (s (linearMap q v) - v) = 0 := by
      rw [map_sub, hs', sub_self]
    exact sub_eq_zero.mp (by
      simpa only [map_sub, LinearMap.sub_apply] using hvanish (s (linearMap q v) - v) hk w)
  have hright (v w : X.V) : H.toForm v (s (linearMap q w)) = H.toForm v w := by
    rw [← H.hermitian.eq (s (linearMap q w)) v, ← H.hermitian.eq w v, hleft]
  have hb (v w : X.V) : b (linearMap q v) (linearMap q w) = H.toForm v w := by
    change H.toForm (s (linearMap q v)) (s (linearMap q w)) = H.toForm v w
    rw [hleft, hright]
  let F : Y.InvariantHermitianForm γ :=
    { toForm := b
      hermitian := ⟨fun v w ↦ H.hermitian.eq (s v) (s w)⟩
      lieInvariant := by
        intro x v w
        obtain ⟨u, rfl⟩ := hq v
        obtain ⟨z, rfl⟩ := hq w
        rw [← (morphism_intertwines q).1 x u,
          ← (morphism_intertwines q).1 (γ.lie x) z, ← map_neg, hb, hb]
        exact H.lieInvariant x u z
      compactInvariant := by
        intro p v w
        obtain ⟨u, rfl⟩ := hq v
        obtain ⟨z, rfl⟩ := hq w
        rw [atPoint_natural (γ.coordinate.point p).ofConv (linearMap q)
          (morphism_intertwines q).2.symm u,
          atPoint_natural p.ofConv (linearMap q) (morphism_intertwines q).2.symm z, hb, hb]
        exact H.compactInvariant p u z }
  refine ⟨F, hb, fun hker ↦ ⟨?_, ?_⟩⟩
  · intro u hu
    obtain ⟨x, rfl⟩ := hq u
    exact hker x fun z ↦ (hb x z).symm.trans (hu (linearMap q z))
  · intro u hu
    obtain ⟨x, rfl⟩ := hq u
    apply hker x
    intro z
    rw [← H.hermitian.eq z x, ← hb]
    exact (congrArg star (hu (linearMap q z))).trans (star_zero ℂ)

end ClassicalFPP.Representations.InvariantHermitianForm
