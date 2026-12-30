import Upq.ThetaFamily

/-! # Frobenius reciprocity and the compact spectrum of the full lift

We use the restriction of intertwining functionals to the inducing
space in the see-saw pair of Loke and Ma. The statement of reciprocity
is on duals. It concerns every highest weight, whether or not it
occurs in the compact spectrum. -/

noncomputable section
namespace Upq
open PolynomialSpace
variable {D : Datum} {a b : ℤ} {r s : ℕ}

namespace Fock
variable (F : Fock D a b r s)

def evaluation (η : Dominant r s)
    (he : ∀ η, ∀ x ∈ F.P.initial η, F.π x ∈ F.G.hw F.T η) :
    F.P.initial η →ₗ[ℂ] F.G.hw F.T η :=
  F.π.restrict (he η)

/-- Compact harmonics and Frobenius reciprocity of the induced
module in Loke–Ma, Proposition 2.1, proof of (7)–(9). -/
structure SeeSaw : Prop where
  hc : F.T.IsHarishChandra
  shape : ∀ η, F.P.initial η ≠ ⊥ → ∃ Q : Shape D.p D.q, η = Q.target r s
  intertwine : ∀ η, ∀ x ∈ F.P.initial η, F.π x ∈ F.G.hw F.T η
  reciprocity : ∀ η, Function.Bijective (F.evaluation η intertwine).dualMap

theorem SeeSaw.stable {F : Fock D a b r s} (h : F.SeeSaw) : F.StableRange := by
  have ho (η : Dominant r s) := LinearMap.dualMap_injective_iff.mp (h.reciprocity η).1
  refine ⟨h.hc,?_,?_⟩
  · intro η hη
    obtain ⟨x,hx,hne⟩ := (F.G.occurs_iff_highest F.T h.hc η).mp hη
    obtain ⟨y,hy⟩ := ho η ⟨x,hx⟩
    apply h.shape
    intro hz
    have he : y = 0 := Subtype.ext (by simpa [hz] using y.property)
    rw [he,map_zero] at hy
    exact hne (congrArg Subtype.val hy.symm)
  · intro Q
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact h.intertwine _ x hx
    · intro x hx
      obtain ⟨y,hy⟩ := ho _ ⟨x,hx⟩
      exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

end Fock
end Upq
