import Upq.AdjugateIdentity

/-! # Transport of the adjugate to a signed order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable {σ : Perm (Fin n)}

theorem Endpoints.delta_eq (h : A.Endpoints u v) (t : ℝ) :
    (A.delta t:ℂ) = ∏ i, (((t:ℂ) - u i) * ((t:ℂ) - v i)) := by
  unfold delta upperEnd lowerEnd
  push_cast
  refine prod_congr rfl ?_
  intro i _
  rcases h i with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rw [hu,hv]
  exact mul_comm _ _

theorem SignedMap.adjugate (X : A.SignedMap σ u v) (h : A.Endpoints u v)
    (hl : L.Rational) (hx : x ∈ L.defining.weight A.γ) (t : ℝ) :
    X.f L.defining (A.adjugate L t x) =
      (A.reorder σ).cofactor L u v t (X.f L.defining x) := by
  have hc := (X.f L.defining).continuous_of_finiteDimensional.comp
    (A.adjugate_cont L (continuous_const (y := x)))
  refine A.off_ext hc ((A.reorder σ).cofactor_cont L u v continuous_const) ?_ t
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hz.solve hl hx
  change X.f L.defining (A.adjugate L z (A.P L z y)) =
    (A.reorder σ).cofactor L u v z (X.f L.defining (A.P L z y))
  rw [X.polynomial hl y hy,adjugate_P,map_smul,cofactor_oriented,h.delta_eq]

theorem SignedMap.adjugate_support (X : A.SignedMap σ u v) (h : A.Endpoints u v)
    (hj : ∃ l, (A.reorder σ).labels = j :: l) (hl : L.Rational)
    (hx : x ∈ L.defining.weight A.γ) (hk : k ≠ j) :
    L.component k (X.f L.defining (A.adjugate L (v j) x)) = 0 := by
  rw [X.adjugate h hl hx,cofactor_support _ _ _ _ hj hk]

end Order
end Upq.Angular
