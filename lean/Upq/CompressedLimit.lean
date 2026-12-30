import Upq.CompressedInverse
import Upq.ResidueMotion
import Upq.RestrictedSlope

/-! # Limits of the compressed inverse on the first auxiliary multiplicities -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Filter Topology Hermitian
variable {δ : Weight n} {b t : ℤ} {s : ℝ}

def CompressedLimit (A : Order n) (L : Space n) (b t : ℤ) : Prop :=
  ∀ s : ℝ, (t:ℝ) ≤ s → ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) → (∀ i, r i ≠ 0) →
  (∀ i, OffLattice (s+r i)) →
  ∀ p ∈ L.defining.weight A.γ, ∀ q ∈ L.defining.weight A.γ,
  ∀ y : ℕ → L.Bundle, (∀ i, A.P L (s+r i) (y i) = L.K b p) →
    ResidueLimit (p = q) ((t:ℝ) < s) r
      (fun i ↦ ⟪A.H L.defining (L.K b q),y i⟫_ℂ)

theorem compressed_base (ha : A.Presents D) (hd : Subtract A.γ δ) (hl : L.Simple δ)
    (ht : Opposition.tests D) (hb : AtMost b D) (hc : b+1 < 2*t)
    (hreg : Opposition.regularAbove D t) : A.CompressedLimit L b t := by
  intro s hs r hr hn ho p hp q hq y hy
  have hw (i) : y i ∈ L.defining.weight A.γ :=
    preimage_stable (((ho i).off A).injective L) _
      (fun _ ↦ A.P_weight hl.rational _) ((hy i).symm ▸ Space.K_weight hl.rational hp b)
  let Y (i) : L.defining.weight A.γ := ⟨y i,hw i⟩
  let X : L.defining.weight A.γ := ⟨L.K b p,Space.K_weight hl.rational hp b⟩
  let Z : L.defining.weight A.γ := ⟨L.K b q,Space.K_weight hl.rational hq b⟩
  let H := A.restricted hl.rational.defining
  have h₁ : (b:ℝ)+1 < 2*s := lt_of_lt_of_le (by exact_mod_cast hc : (b:ℝ)+1 < 2*t)
    (by linarith)
  refine residue_limit (w := H X) (w' := H Z) (y := Y)
    (restrictedP_symm ha hl.rational s) (restricted_kernel ha hl.rational s)
    (derivative_kernel ha hl.rational s) ?_ ?_ ?_ ?_ hr hn ?_
  · intro v hv
    rw [show ⟪H Z,v⟫_ℂ = ⟪Z,H v⟫_ℂ from restricted_symm ha hl.rational.defining Z v,hv,
      inner_zero_right]
  · intro h
    subst q
    rfl
  · intro v hv
    change 0 < (⟪(A.derivative hl.rational s v).val,v.val⟫_ℂ).re
    rw [derivative_apply]
    exact Opposition.slope_positive ht ha hb hd hl v.property (fun h ↦ hv (Subtype.ext h)) h₁
  · intro h v hv
    exact Subtype.ext (hreg A ha L hl.rational s h v.val v.property (congrArg Subtype.val hv))
  · intro i
    rw [restricted_taylor]
    apply Subtype.ext
    exact congrArg (A.H L.defining) (hy i)

end Order
end Upq.Angular
