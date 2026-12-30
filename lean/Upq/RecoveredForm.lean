import Upq.KernelDetection
import Upq.LeadingPositive

/-! # Recovery of the full sign in Lemma 11.3 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Filter Topology Hermitian
variable {δ : Weight n} {b t : ℤ} {s : ℝ}
variable (ha : A.Presents D) (hl : L.Rational) (hb : AtMost b D)
    (h : A.CompressedLimit L b t)
include ha hl hb h

theorem compressed_derivative (hs : (t:ℝ) ≤ s) :
    RealizedDerivative (A.restrictedP hl s) (A.derivative hl s)
      (A.restrictedHK hl b) ((t:ℝ) < s) := by
  obtain ⟨r,hr,hn,ho⟩ := off_sequence s
  apply realized_derivative (restrictedP_symm ha hl s) (restrictedHK_detects ha hl hb s)
    (restricted_kernel ha hl s) (derivative_kernel ha hl s)
    (restrictedHK_radical ha hl b) hr hn
  intro x
  choose y hy he using fun i ↦ ((ho i).off A).solve hl (Space.K_weight hl x.property b)
  refine ⟨fun i ↦ ⟨y i,hy i⟩,?_,?_⟩
  · intro z φ hφ
    obtain ⟨ψ,a,hm,ht,hd,ha'⟩ := h s hs (r ∘ φ) (hr.comp hφ.tendsto_atTop)
      (fun i ↦ hn _) (fun i ↦ ho _) x.val x.property z.val z.property
      (y ∘ φ) (fun i ↦ he _)
    exact ⟨ψ,a,hm,ht,fun e ↦ hd (congrArg Subtype.val e),ha'⟩
  · intro i
    rw [restricted_taylor]
    exact Subtype.ext (congrArg (A.H L.defining) (he i))

theorem recovered_form (hp : A.PolyNonnegative L t) : A.Nonnegative L.defining := by
  have hs : (A.restrictedP hl t).IsPositive := ⟨restrictedP_symm ha hl _,fun v ↦ hp _ v.property⟩
  have hpos : (A.restricted hl.defining).IsPositive := by
    refine leading_positive (fun r ↦ A.restrictedP hl (t+r))
      (restricted_symm ha hl.defining) hs (fun r ↦ restrictedP_symm ha hl _)
      (fun r v ↦ (A.restricted_taylor hl t r v).symm) ?_
      (fun r ↦ restricted_kernel ha hl _) ?_
    · intro v hv hn
      exact ((compressed_derivative ha hl hb h le_rfl).positive
        (restrictedHK_detects ha hl hb _) (derivative_symm ha hl _) (derivative_kernel ha hl _)
        hv hn).1
    · intro r hr v hv
      by_contra hn
      have ht := lt_add_of_pos_right (t:ℝ) hr
      exact ((compressed_derivative ha hl hb h ht.le).positive
        (restrictedHK_detects ha hl hb _) (derivative_symm ha hl _) (derivative_kernel ha hl _)
        hv hn).2 ht
  exact fun v hv ↦ hpos.2 ⟨v,hv⟩

end Order
end Upq.Angular
