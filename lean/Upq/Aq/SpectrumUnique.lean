import Upq.Aq.Coordinates
import AlgebraicFPP.UnitaryInfinitesimalOrbit

/-! # Infinitesimal characters in integral coordinates -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour Langlands.RealCoveringGroups
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q n : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair} {L R : Multiset ℤ}

namespace Central
def parameter (f : Fin n → ℤ) (i : Fin n) : ℂ :=
  ((f i : ℝ) + (1 - (n : ℝ))/2 : ℝ)

def character (f : Fin n → ℤ) := matrixShiftedCartanCharacter n (lowerCartanProjection n) (parameter f)

theorem character_of_row {f : Fin (p+q) → ℤ}
    (h : G.coords.HasMatrixInfinitesimalCharacter X
      (fun i ↦ (f i : ℝ) + (1 - ((p+q : ℕ) : ℝ))/2)) :
    HasInfinitesimalCharacter (G.coords.matrixAction X) (character f) :=
  unitaryMatrixInfinitesimalCharacter_projection G.coords X _ _ (lowerCartanProjection_spec _) h

theorem row_iff {f : Fin (p+q) → ℤ} :
    G.coords.HasMatrixInfinitesimalCharacter X
      (fun i ↦ (f i : ℝ) + (1 - ((p+q : ℕ) : ℝ))/2) ↔
      HasInfinitesimalCharacter (G.coords.matrixAction X) (character f) :=
  ⟨character_of_row,unitaryMatrixInfinitesimalCharacter_of_projection G.coords X _⟩

end Central

def physical (n : ℕ) (t : ℤ) := (t:ℝ) + (1-(n:ℝ))/2

theorem physical_inj (n : ℕ) : Function.Injective (physical n) := by
  intro a b h
  exact Int.cast_injective (add_right_cancel h : (a:ℝ) = b)

/-- On every nonzero module the integral row is determined as a
multiset. This includes the singular characters. -/
theorem Spectrum.unique (h : Nontrivial X.V) (hl : Spectrum G X L) (hr : Spectrum G X R) :
    L = R := by
  obtain ⟨f,rfl,hf⟩ := hl
  obtain ⟨f',rfl,hf'⟩ := hr
  apply Multiset.map_injective (physical_inj (p+q))
  rw [Multiset.map_coe,Multiset.map_coe,List.map_ofFn,List.map_ofFn,Multiset.coe_eq_coe]
  exact (G.coords.character_iff_permutation X _ _ hf').mp hf

end Upq.Aq

end
