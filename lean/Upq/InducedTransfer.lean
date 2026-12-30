import Upq.OmittedKernel
import Upq.PositiveCover
import Upq.WeightImage

/-! # Positivity on the simple subquotient from the block matrix -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem poly_of_comparison (ha : A.Presents D) (hl : L.Rational) (z : ℝ)
    (hp : A.Nonnegative L.defining) (J : Module.End ℂ L.Bundle)
    (hj : ∀ v ∈ L.defining.weight A.γ, J v = 0 → A.H L.defining v = 0)
    (hk : ∀ s : ℝ, 0 < s → ∀ v ∈ L.defining.weight A.γ,
      J (A.P L z v + (s:ℂ) • v) = 0 → J v = 0) : A.PolyNonnegative L z := by
  suffices he : (A.restrictedP hl z).IsPositive from fun v hv ↦ he.2 ⟨v,hv⟩
  apply Hermitian.positive_of_cover (hp.psd ha hl.defining) (restrictedP_symm ha hl z)
  · intro v hv
    exact Subtype.ext (polynomial_radical ha hl v.property (congrArg Subtype.val hv) z)
  intro s hs v
  let P := A.P L z + (s:ℂ) • 1
  have h (x) (hx : x ∈ L.defining.weight A.γ) : P x ∈ L.defining.weight A.γ :=
    Submodule.add_mem _ (A.P_weight hl z hx) (Submodule.smul_mem _ _ hx)
  obtain ⟨u,hu,he⟩ := Hermitian.solve_modulo hj h (hk s hs) v.property
  refine ⟨⟨u,hu⟩,Subtype.ext ?_⟩
  change A.H L.defining (A.P L z u) + (s:ℂ) • A.H L.defining u = A.H L.defining v.val
  rw [← map_smul,← map_add]
  exact he

theorem poly_of_induced (ha : A.Presents D) (hb : (A.adjoinAt x j k).Presents (x ::ₘ D))
    (hm : M.Rational) (z : ℝ) (hp : (A.adjoinAt x j k).Nonnegative M.defining)
    (hk : ∀ s : ℝ, 0 < s → ∀ v ∈ M.defining.weight (A.adjoinAt x j 0).γ,
      A.H (M.defining.omitAt j) ((A.adjoinAt x j 0).P M z v + (s:ℂ) • v) = 0 →
        A.H (M.defining.omitAt j) v = 0) : (A.adjoinAt x j k).PolyNonnegative M z := by
  obtain ⟨X⟩ := hb.to_first
  refine poly_of_comparison hb hm z hp ((A.H (M.defining.omitAt j)).comp (X.f M.defining))
    (fun _ hv ↦ induced_radical X ha hb hm.defining hv) ?_
  intro s hs v hv he
  rw [comp_apply,map_add,map_smul,X.polynomial hm v hv] at he
  exact hk s hs _ (X.weight hm.defining _ hv) he

end Order
end Upq.Angular
