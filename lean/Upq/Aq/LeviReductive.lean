import ClassicalFPP.SectionTenSubgroup
import Upq.Aq.ExteriorProduct

/-! # Inserting one compact factor and leaving the other factors fixed -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

section
attribute [local instance] AlgHom.convGroup
open Rows
variable {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B]

/-- A compact coordinate map preserving the blocks descends to the Levi quotient. -/
def Realized.descend {D : Type} [CommRing D] [HopfAlgebra ℂ D] (L : Realized d G B)
    (g : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] D) (h : ∀ i j, d.block i ≠ d.block j →
      g (G.coords.compactCoordinateMatrix i j) = 0) :
    {f : B →ₐc[ℂ] D // ∀ a, f (L.restrict a) = g a} := by
  have hq := SectionTen.bialgebra_factor L.restrict L.surj g (by
    rw [L.ker,Layout.compactIdeal]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,j,hij,rfl⟩
    exact h i j hij)
  exact ⟨hq.choose,DFunLike.congr_fun hq.choose_spec⟩

namespace ColumnEmbedding
variable {p' q' : ℕ} {k : Fin J.length} (u : Nest.Within d k p' q') (L : Realized d G B)
  (H : UnitaryPair p' q')
local notation "𝒜" => ℂ ⊗[ℝ] H.A₀

theorem splits : Rows.splits (p := p) (q := q)
    (GroupMatrix.insert u.idx H.coords.compactCoordinateMatrix) := by
  intro i j h
  by_cases hi : i ∈ Set.range u.idx
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range u.idx
    · obtain ⟨b,rfl⟩ := hj
      rw [GroupMatrix.inside]
      rw [u.rows,u.rows] at h
      exact Rows.unitary H _ _ h
    exact GroupMatrix.cross _ _ _ _ hj
  rw [GroupMatrix.outside _ _ _ _ hi,if_neg]
  rintro rfl
  exact h Iff.rfl

def embedding : B →ₐc[ℂ] 𝒜 :=
  (L.descend (Rows.coordinate (GroupMatrix.group u.idx _ (GroupMatrix.unitary H))
    (splits u H) G) (by
      intro i j h
      rw [Rows.coordinate_entry]
      by_cases hi : i ∈ Set.range u.idx
      · obtain ⟨a,rfl⟩ := hi
        exact GroupMatrix.cross _ _ _ _ (fun hj ↦ h ((u.member a).trans ((u.range _).mp hj).symm))
      rw [GroupMatrix.outside _ _ _ _ hi,if_neg (fun he ↦ h (congrArg d.block he))])).val

theorem restrict_entry (i j) :
    embedding u L H (L.restrict (G.coords.compactCoordinateMatrix i j)) =
      GroupMatrix.insert u.idx H.coords.compactCoordinateMatrix i j := by
  unfold embedding
  exact ((L.descend _ _).property _).trans (Rows.coordinate_entry _ _ _ _ _)

end ColumnEmbedding
end

end Upq.Aq

end
