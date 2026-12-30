import Upq.CompressedLimit
import Upq.LiftImage

/-! # Propagating the limits through one row of the initial block -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Filter Topology Hermitian
variable {δ : Weight n} {b t : ℤ} {s : ℝ}
variable {x : Row} {k : Fin (n+1)}

theorem inverse_factors (hu : x.u < t) (hs : (t:ℝ) ≤ s)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i ↦ firstTerm x (s+r i)) atTop (𝓝 (firstTerm x s)) ∧
    Tendsto (fun i ↦ inverseFactor x (s+r i)) atTop (𝓝 (inverseFactor x s)) ∧
    0 ≤ inverseFactor x s := by
  have ha : 1 ≤ s-x.u := by
    have h : (x.u:ℝ)+1 ≤ t := by exact_mod_cast (show x.u+1 ≤ t by omega)
    linarith
  have hc : 1 ≤ s-x.v := by
    have h : (x.v:ℝ) ≤ x.u := by exact_mod_cast x.valid
    linarith
  have h : Tendsto (fun i ↦ s+r i) atTop (𝓝 s) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := s)).add hr
  have h₁ := (h.sub (tendsto_const_nhds (x := (x.u:ℝ)))).inv₀ (by linarith : s-x.u ≠ 0)
  have h₂ := (h.sub (tendsto_const_nhds (x := (x.v:ℝ)))).inv₀ (by linarith : s-x.v ≠ 0)
  exact ⟨h₁.mul h₂,(h₁.sub tendsto_const_nhds).mul (h₂.sub tendsto_const_nhds),
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ ha))
      (sub_nonpos.mpr (inv_le_one_of_one_le₀ hc))⟩

theorem compressed_step (hs : (A.prepend x k).Presents D)
    (hb : ∀ i, A.γ i ≤ x.γ) (hu : x.u < t)
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ x.γ))
    (h : A.CompressedLimit L x.γ t) : (A.prepend x k).CompressedLimit M x.γ t := by
  obtain ⟨F⟩ := hl.headFace hm
  intro s ht r hr hn ho p hp q hq w hw
  rw [prepend_γ] at hp hq
  choose f hf he using fun v (hv : v ∈ M.defining.weight (frontWeight A.γ x.γ)) ↦
    F.K_image hl hm hv
  choose y _ hy using fun i ↦ ((ho i).off A).solve hl.rational
    (Space.K_weight hl.rational (hf p hp) x.γ)
  obtain ⟨h₁,h₂,h₃⟩ := inverse_factors hu ht hr
  have hlim := h s ht r hr hn ho _ (hf p hp) _ (hf q hq) y hy
  have ha : ResidueLimit (p = q) ((t:ℝ) < s) r
      (fun i ↦ ⟪A.H L.defining (L.K x.γ (f q hq)),y i⟫_ℂ) := by
    obtain ⟨φ,a,hφ,hc,hd,hz⟩ := hlim
    exact ⟨φ,a,hφ,hc,fun e ↦ hd (by subst q; rfl),hz⟩
  apply ha.affine (u := ⟪A.H L.defining (L.K x.γ (f q hq)),f p hp⟫_ℂ) hr h₁ h₂ h₃
  intro i
  rw [← he q hq]
  exact compressed_inverse F hl.rational hm.rational hs hb (hf p hp) (hf q hq) (ho i)
    ((hw i).trans (he p hp).symm) (hy i)

end Order
end Upq.Angular
