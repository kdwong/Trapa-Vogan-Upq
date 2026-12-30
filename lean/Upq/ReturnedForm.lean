import Upq.MarkedSum
import Upq.ColumnPullback
import Upq.PassageMap

/-! # The old opposition form on the two lowering maps -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Interlacing
variable {n : ℕ} {A : Order n} {M : Space (n+1)} {D : Rows} {x : Row}
    {j m : Fin (n+1)} {E : Type} [AddCommGroup E] [Module ℂ E]
    {π : Fin n → Module.End ℂ (Double E)} {p : Interlacing (Module.End ℂ E)}
    {Φ : Double E →ₗ[ℂ] M.V} {B : Module.End ℂ E}

theorem returned_form (ha : A.Presents D)
    (hb : (A.adjoinAt x j m).Presents (x ::ₘ D))
    (hm : M.Rational) (hp : (A.adjoinAt x j m).Nonnegative M)
    (hr : 0 < x.radius) (ht : ∀ i, 0 < x.radius - A.ν i + A.distance x.γ i)
    (b : A.RadialBlocks π p.upper p.lower p.K A.ν (A.distance x.γ))
    (hw : ∀ z, Φ z ∈ M.weight (A.adjoinAt x j m).γ)
    (hc : ∀ i z, M.casimir (A.adjoinAt x j m).γ j (j.succAbove i) (Φ z) = Φ (π i (p.K z)))
    (he : ∀ z, B z = 0 → A.H (M.omitAt j) (Φ (p.second z)) = 0) :
    ColumnForm (E := E) A x π p B Φ (A.H (M.omitAt j)) := by
  have hs (u v) : ⟪A.H (M.omitAt j) (Φ u),Φ v⟫_ℂ = ⟪Φ u,A.H (M.omitAt j) (Φ v)⟫_ℂ :=
    hermitian ha (hm.omitAt j) (Space.omit_weight (hw u)) (Space.omit_weight (hw v))
  have hK (z) : Φ (p.K z) = M.markedSum (A.adjoinAt x j m).γ j (Φ z) := by
    rw [Space.marked_sum hm (hw z)]
    simp only [hc,← map_sum,b.parts.total]
  obtain ⟨f,hf,ef⟩ := middle_opposition ha hb hm
    (fun i ↦ by rw [← A.distance_eq x j m i]; exact ht i)
  have e (u v) :
      ⟪A.H (M.omitAt j) (Φ (A.radialReturn π p.K A.ν (A.distance x.γ) x.radius u)),Φ v⟫_ℂ =
      ⟪(A.adjoinAt x j m).H M (f (Φ u)),f (Φ v)⟫_ℂ := by
    rw [← b.roundTrip hc hr ht,ef _ (hw u) _ (hw v)]
  refine ⟨he,hs,?_,?_,?_⟩
  · intro u v
    rw [hs,hK,hK,Space.marked_pair hm,Space.marked_old hm]
  · intro u v
    rw [e,← inner_conj_symm (Φ u),e,hermitian hb hm (hf _ (hw v)) (hf _ (hw u)),inner_conj_symm]
  · intro u
    rw [e]
    exact hp _ (hf _ (hw u))

end Upq.Angular.Order
