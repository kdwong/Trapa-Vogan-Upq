import Upq.PositionForm
import Upq.TriangleInverse

/-! # Continuity and invertibility between consecutive integers -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}

namespace Order

theorem nonintegral {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (r : ℤ) : t ≠ (r:ℝ) := by
  rintro rfl
  have hp : 0 < r := by exact_mod_cast ht.1
  have hq : r < 1 := by exact_mod_cast ht.2
  omega

theorem lattice_gap (a b : ℤ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (he : ε = 1 ∨ ε = -1) (k : ℕ) : (a:ℝ) + ε*(t+k) ≠ b := by
  intro h
  rcases he with rfl|rfl
  · apply nonintegral ht (b-a-k)
    push_cast
    linarith
  · apply nonintegral ht (a-b-k)
    push_cast
    linarith

theorem position_injective (A : Order n) (L : Space n) (i : Fin (d+1)) (z : ℝ)
    (hu : ∀ k, z ≠ ((A.row k).u : ℝ)) (hv : ∀ k, z ≠ ((A.row k).v : ℝ)) :
    Function.Injective (A.position L i z) := by
  have hs := (L.permuteFactors (swap 0 i)).injective
  exact hs.comp ((P_injective (L.power d) hu hv).comp hs)

theorem P_continuous (A : Order n) (L : Space n) :
    Continuous fun p : ℝ × L.Bundle ↦ A.P L p.1 p.2 := by
  have h : Continuous fun p : ℝ × L.Bundle ↦ A.T L p.1 p.2 :=
    ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd).sub
      ((A.above L).continuous_of_finiteDimensional.comp continuous_snd)
  exact ((Complex.continuous_ofReal.comp continuous_fst).smul h).sub
      ((A.below L).continuous_of_finiteDimensional.comp h)

theorem position_continuous (A : Order n) (L : Space n) (i : Fin (d+1)) :
    Continuous fun p : ℝ × (L.power (d+1)).V ↦ A.position L i p.1 p.2 := by
  have h := (L.shuffle (swap 0 i)).continuous_of_finiteDimensional
  exact h.comp ((A.P_continuous _).comp (continuous_fst.prodMk (h.comp continuous_snd)))

end Order
end Upq.Angular
