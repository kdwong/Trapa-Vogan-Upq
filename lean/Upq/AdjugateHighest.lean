import Upq.MarkedMinor
import Upq.PieriComponent
import Upq.PropagateRegularity
import Upq.TensorColumn
import Upq.DominanceBox

/-! # The adjugate applied to the compact highest line -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable {σ : Perm (Fin n)} {a : ℤ}

theorem adjugate_inner (ha : A.Presents D) (hl : L.Simple (A.γ-box j))
    (hx : x ∈ L.defining.weight A.γ) (hk : ∀ i k, i < k → L.defining.E i k x = 0)
    (h : A.Movable j a) :
    ⟪x,A.adjugate L a x⟫_ℂ = (A.minor a j:ℂ) * ⟪L.component j x,L.component j x⟫_ℂ := by
  have he := fixes_highest ha hl.rational.defining hx hk
  have hf := adjugate_adjoint ha hl.rational hx hx a
  rw [hermitian ha hl.rational.defining (adjugate_weight hl.rational hx a) hx,he] at hf
  have hr : ((⟪x,A.adjugate L a x⟫_ℂ).re:ℂ) = ⟪x,A.adjugate L a x⟫_ℂ :=
    Complex.conj_eq_iff_re.mp (by rw [inner_conj_symm,hf])
  rw [← hr,adjugate_marked ha.2.1 hl hx hk h.cast,mass,Complex.ofReal_mul,mul_comm]
  congr 1
  exact Complex.conj_eq_iff_re.mp (inner_conj_symm _ _)

theorem SignedMap.marked (X : A.SignedMap σ u v) (ha : A.Presents D)
    (hu : A.Endpoints u v) (hj : ∃ l, (A.reorder σ).labels = j :: l) (h : A.Movable j (v j))
    (hl : L.Simple (A.γ-box j)) (hx : x ∈ L.defining.weight A.γ)
    (hk : ∀ i k, i < k → L.defining.E i k x = 0) :
    X.f L.defining (A.adjugate L (v j) x) =
      (A.minor (v j) j:ℂ) • L.insertAt j (L.component j x) := by
  by_cases hn : x = 0
  · simp [hn]
  let y := X.f L.defining (A.adjugate L (v j) x)
  have hy : y ∈ L.defining.weight A.γ :=
    X.weight hl.rational.defining _ (adjugate_weight hl.rational hx _)
  have he : y = L.insertAt j (L.component j y) := by
    apply L.bundle_ext
    intro k
    rw [insert_apply]
    split
    · subst k; rfl
    · rename_i hkj
      exact X.adjugate_support hu hj hl.rational hx (Ne.symm hkj)
  change y = _
  rw [he,← map_smul]
  congr 1
  refine hl.by_highest_inner ((L.defining_weight _ _).mp hx j)
    (greatest_component ha.2.1 hl hx hk hn).1 ((L.defining_weight _ _).mp hy j)
    (Submodule.smul_mem _ _ ((L.defining_weight _ _).mp hx j)) ?_
  rw [← L.insert_inner,← he,inner_smul_right,← adjugate_inner ha hl hx hk h]
  exact X.projection hl.rational.defining x hx hk _

end Order
end Upq.Angular
