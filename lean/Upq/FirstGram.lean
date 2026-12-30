import Upq.UpperPencil
import Upq.MomentDescent

/-! # The two necessary inequalities on a first face -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Hermitian
variable {n : ℕ} {A : Order n} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {k : Fin (n+1)} {δ : Weight n}

variable (ha : A.Presents D) (hb : AtMost x.γ D)
    (hs : (A.prepend x k).Presents (x ::ₘ D)) (F : L.HeadFace M x.γ)
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ x.γ))
    (ht : (A.prepend x k).Nonnegative M.defining)

include ha hb hs F hl hm ht

theorem first_gram {p q : L.Bundle} (hp : p ∈ L.defining.weight A.γ)
    (hq : q ∈ L.defining.weight A.γ) :
    0 ≤ insertedSquare (A.H L.defining) (L.K x.γ) (A.P L (x.u+1)) (x.u-x.v) p q := by
  have h := first_moments ha hb hs F hl hm
  obtain ⟨r,hr⟩ := h.exists_match hq
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  have he (q : L.Bundle) (_ : q ∈ L.defining.weight A.γ) :
      A.increment L x.γ x.u q = A.P L (x.u+1) q - ((x.u-x.v : ℝ) : ℂ) • q := by
    rw [increment,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Row.γ]
    push_cast
    module
  rw [← h.value (fun _ hu _ hv ↦ hermitian ha hl.rational.defining hu hv)
    (fun _ hu _ hv ↦ hermitian hs hm.rational.defining hu hv)
    (fun _ hu _ hv ↦ polynomial_adjoint ha hl.rational hu hv _)
    (fun _ ↦ A.P_weight hl.rational _) he
    (fun _ hv ↦ lift_square F hl.rational hm.rational hs hb' hv) hr hp]
  exact ht _ (Submodule.sub_mem _ (h.stableF _ hp) (h.mem hr).2)

theorem first_inequalities (he : Extreme x D) :
    (A.restrictedHK hl.rational x.γ).IsPositive ∧
      (A.restrictedP hl.rational (x.v+1)).IsPositive := by
  have hk (p : L.defining.weight A.γ) :
      0 ≤ (⟪A.weightCasimir hl.rational x.γ p,p⟫_ℂ).re := by
    have h : 0 ≤ (⟪F.pair p.val 0,F.pair p.val 0⟫_ℂ).re :=
      inner_self_nonneg (𝕜 := ℂ) (x := F.pair p.val 0)
    rw [F.pair_inner hm.rational,inner_zero_left,add_zero] at h
    exact h
  have eK : A.restricted hl.rational.defining * A.weightCasimir hl.rational x.γ =
      A.restrictedHK hl.rational x.γ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  have eP : A.restricted hl.rational.defining * A.weightPolynomial hl.rational (x.v+1) =
      A.restrictedP hl.rational (x.v+1) := LinearMap.ext fun _ ↦ Subtype.ext rfl
  rw [← eK,← eP]
  refine moment_descent (V := L.defining.weight A.γ) (m := (x.u:ℝ)-x.v)
    (H := A.restricted hl.rational.defining) (K := A.weightCasimir hl.rational x.γ)
    (B := A.weightPolynomial hl.rational (x.u+1))
    (C := A.weightPolynomial hl.rational (x.v+1))
    (restricted_symm ha hl.rational.defining) (eK.symm ▸ restrictedHK_symm ha hl.rational x.γ)
    (eP.symm ▸ restrictedP_symm ha hl.rational (x.v+1)) hk
    (fun q ↦ Subtype.ext (endpoint_difference x q.property)) (upper_onto ha hl.rational he)
    ?_
  intro p q
  change 0 ≤ insertedSquare (A.H L.defining) (L.K x.γ) (A.P L (x.u+1)) (x.u-x.v)
    p.val q.val
  exact first_gram ha hb hs F hl hm ht p.property q.property

end Upq.Angular.Order
