import Upq.EndComponents
import Upq.CutPrefix

/-! # The two possible roots of the adjoint triangle equation -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable {x : L.Bundle} {z : ℝ} {b : ℤ} {μ : ℂ}
open scoped Classical

theorem radial_bound (ha : A.Presents D) (hb : AtMost b D) (i : Fin n) :
    2 * A.lowerEnd i ≤ b := by
  have h := hb _ (row_mem ha i)
  have := (A.row i).valid
  unfold lowerEnd
  unfold Row.γ at h
  omega

theorem eigenvalue_at_first {i : Fin n} (hi : A.FirstSupport L x i)
    (he : A.down L A.lowerEnd z (A.up L A.upperEnd z x) = μ • x)
    (hx : x ∈ L.defining.weight A.γ) (hk : L.K b x = 0) :
    μ = ((z:ℂ)-A.lowerEnd i) * ((z:ℂ)-b-1+A.lowerEnd i) := by
  have hh := A.adjoint_sum hx b z
  rw [hk,add_zero] at hh
  have hv (j) (hj : A.earlier j i) : L.component j (A.up L A.upperEnd z x) = 0 := by
    have h := congrArg (L.component j) hh
    rw [map_add,down_at (fun l hl ↦ hi.2 l (lt_trans hl hj)),map_smul,hi.2 j hj,
      smul_zero,smul_zero,add_zero] at h
    exact h
  have hh' := congrArg (L.component i) hh
  rw [map_add,down_at hi.2,map_smul] at hh'
  have e := congrArg (L.component i) he
  rw [down_at hv,eq_sub_of_add_eq hh',← sub_smul,smul_smul,map_smul] at e
  rw [← smul_left_injective ℂ hi.1 e]
  ring

theorem down_at_first (ha : A.Presents D) (hb : AtMost b D)
    {i : Fin n} (hi : A.FirstSupport L x i)
    (he : A.down L A.lowerEnd z (A.up L A.upperEnd z x) = μ • x)
    (hx : x ∈ L.defining.weight A.γ) (hk : L.K b x = 0) :
    A.down L A.lowerEnd z x = ((z:ℂ)-A.lowerEnd i) • x := by
  have he' := eigenvalue_at_first hi he hx hk
  have hh := A.adjoint_sum hx b z
  rw [hk,add_zero] at hh
  let y := A.down L A.lowerEnd z x - ((z:ℂ)-A.lowerEnd i) • x
  have hy : A.down L A.lowerEnd z y = ((z:ℂ)-b-1+A.lowerEnd i) • y := by
    rw [eq_sub_of_add_eq hh,map_sub,map_smul,he'] at he
    dsimp [y]
    rw [map_sub,map_smul,eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp he).symm]
    module
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨j,hj⟩ := down_eigen hn hy
  have h : (A.lowerEnd i:ℂ) + A.lowerEnd j = b+1 := by linear_combination -hj
  have h' : A.lowerEnd i + A.lowerEnd j = b+1 := by exact_mod_cast h
  have hi' := radial_bound ha hb i
  have hj' := radial_bound ha hb j
  omega

end Order
end Upq.Angular
