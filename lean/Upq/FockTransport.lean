import Upq.FockColumns
import Upq.SourceSigns

/-! # Comparing harmonic spaces at successive ranks -/

noncomputable section
namespace Upq

theorem involutive_surjection {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    (e : V ≃ₗ⋆[ℂ] W) (f : V →ₗ⋆[ℂ] W) (h : Function.Injective f) :
    Function.Surjective f := by
  let g : V →ₗ[ℂ] V := e.symm.toLinearMap.comp f
  have hg : Function.Injective g := e.symm.injective.comp h
  have hs := LinearMap.injective_iff_surjective.mp hg
  intro y
  obtain ⟨x,hx⟩ := hs (e.symm y)
  exact ⟨x,e.symm.injective hx⟩

namespace PolynomialSpace
variable {D : Datum} {a b : ℤ} {r s : ℕ}

abbrev Model (D : Datum) (r s : ℕ) := PolynomialSpace r s 0 ((D.q : ℤ)-D.p)

abbrev Harmonic (P : Model D r s) (Q : Shape D.p D.q) := P.initial (Q.target r s)

variable {P : Model D r s} {R : Model D (r+1) (s+1)}
    {hr : D.p+D.q ≤ r} {hs : D.p+D.q ≤ s}
    (g : P.Inclusion R (Columns.standard hr hs)) (Q : Shape D.p D.q)

def onHarmonics : Harmonic P Q →ₗ[ℂ] Harmonic R Q :=
  g.map.restrict (fun _ hx ↦ g.preserves_shape hr hs Q hx)

/-- Transport the original basis by inserting unused variables.
The Cauchy isomorphism at the new rank is used only to prove surjectivity. -/
def extend (e : D.Source a b Q ≃ₗ⋆[ℂ] Harmonic P Q)
    (f : D.Source a b Q ≃ₗ⋆[ℂ] Harmonic R Q) :
    D.Source a b Q ≃ₗ⋆[ℂ] Harmonic R Q :=
  let t := (onHarmonics g Q).comp e.toLinearMap
  have ht : Function.Injective t := fun _ _ h ↦
    e.injective (Subtype.ext (g.injective (congrArg Subtype.val h)))
  LinearEquiv.ofBijective t ⟨ht,involutive_surjection f t ht⟩

theorem extend_apply (e : D.Source a b Q ≃ₗ⋆[ℂ] Harmonic P Q)
    (f : D.Source a b Q ≃ₗ⋆[ℂ] Harmonic R Q) (x : D.Source a b Q) :
    (extend g Q e f x).val = g.map (e x).val := rfl

end PolynomialSpace
end Upq
