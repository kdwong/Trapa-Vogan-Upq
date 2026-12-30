import Upq.DropTransport
import Upq.GeneratedImage

/-! # Positivity after lowering one signed endpoint -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A B : Order n} {D R : Rows} {L M : Space n} {j : Fin n}
namespace Drop
variable {S : Drop A B j} {x y : L.Bundle} {v w : L.V}

theorem compare_polynomial (ha : A.Presents D) (hb : B.Presents R)
    (hl : L.Rational) (hx : x ∈ S.compareSpace L.defining) (z : ℝ) :
    B.P L z x ∈ S.compareSpace L.defining := by
  let f (z : ℝ) := B.P L z x
  have hc : Continuous f := (B.P_continuous L).comp (continuous_id.prodMk continuous_const)
  have ht : IsClosed (f ⁻¹' (S.compareSpace L.defining : Set _)) :=
    (S.compareSpace L.defining).closed_of_finiteDimensional.preimage hc
  suffices h : ({(S.v j:ℝ)} : Set ℝ)ᶜ ⊆ f ⁻¹' (S.compareSpace L.defining : Set _) from
    closure_minimal h ht (dense_compl_singleton (S.v j:ℝ) z)
  intro t (hne : t ≠ (S.v j:ℝ))
  have he : ((t:ℂ)-S.v j) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  exact ((S.compareSpace L.defining).smul_mem_iff_of_isUnit he.isUnit).mp
    (compare_scaled ha hb hl hx t)

theorem compare_generated (S : Drop A B j) (ha : A.Presents D) (hb : B.Presents R)
    (hv : B.Generated L v) : v ∈ S.compareSpace L := by
  induction hv with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | smul c _ h => exact Submodule.smul_mem _ c h
  | lowest hl hx => exact S.lowest ha hb hl hx
  | natural hl hm f hf _ h => exact compare_map hl hm f hf h
  | auxiliary hl z _ h => exact compare_polynomial ha hb hl h z

theorem nonnegative_after (S : Drop A B j) (ha : A.Presents D) (hb : B.Presents R)
    (hp : A.AdjPositive (S.v j)) (hl : L.Rational) : B.Nonnegative L :=
  nonnegative_of_generated hb hl fun _ h ↦
    nonnegative ha hb hp hl (S.compare_generated ha hb h)

end Drop
end Upq.Angular.Order
