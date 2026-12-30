import Upq.InsertedPositive
import Upq.SymmetricImage
import Upq.TopComponent

/-! # Nonnegativity on each compact type of the enlarged list -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

theorem inserted_space {D : Rows} (ha : A.Presents D) {x : Row}
    (ha' : (A.prepend x 0).Presents (x ::ₘ D))
    (hb : ∀ i, A.γ i ≤ x.γ) (hu : ∀ y ∈ D, y.u ≤ x.u)
    (hp : Opposition.positive D) (hq : Opposition.polynomial D (x.v+1))
    {δ : Weight (n+1)} (hm : M.Simple δ) : (A.prepend x 0).Nonnegative M := by
  let τ : Weight n := fun i ↦ δ i.succ
  have hτ : Antitone τ := fun _ _ h ↦ hm.dominant (Fin.succ_le_succ_iff.mpr h)
  have e : δ = frontWeight τ (δ 0) := by
    funext i
    induction i using Fin.cases <;> simp [τ]
  have hm' : M.Simple (frontWeight τ (δ 0)) := by rwa [← e]
  obtain ⟨L,hl⟩ := Space.External.simple hτ
  obtain ⟨F⟩ := hl.headFace hm'
  intro v hv
  by_cases hv' : v = 0
  · simp [hv']
  have h := hm.zero_bound hv hv'
  rw [prepend_γ,front_zero] at h
  let d := (δ 0 - x.γ).toNat
  have hd : δ 0 = x.γ + d := by unfold d; omega
  rw [prepend_γ,show x.γ = δ 0 - d by omega] at hv
  obtain ⟨y,hy,rfl⟩ := F.sym_preimage hl hm' hv
  exact inserted_positive ha ha' hb hu hl.rational hm.rational F.toHeadMap hd hp hq hy

end Order
end Upq.Angular
