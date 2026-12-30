import Upq.LowerImages
import Upq.SymmetricWeight

/-! # Surjectivity of the map in (39) on symmetric tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

def symmetrize (L : Space n) (d : ℕ) (y : (L.power d).V) :=
  (Fintype.card (Perm (Fin d)) : ℂ)⁻¹ • ∑ σ : Perm (Fin d), L.shuffle σ y

theorem symmetrize_mem {y : (L.power d).V} (hy : y ∈ (L.power d).weight η) :
    L.symmetrize d y ∈ L.symWeight d η := by
  refine ⟨Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun σ _ ↦ L.shuffle_weight σ hy),?_⟩
  intro i j _
  rw [Complex.ofReal_one,one_smul,symmetrize,map_smul,map_sum]
  simp only [shuffle_product]
  exact congrArg (fun v ↦ (Fintype.card (Perm (Fin d)) : ℂ)⁻¹ • v)
    (Equiv.sum_comp (Equiv.mulLeft (swap i j)) fun σ ↦ L.shuffle σ y)

theorem LayerMap.φ_symmetrize (F : LayerMap L M b) (hm : M.Rational)
    (y : (L.power d).V) : F.φ hm d (L.symmetrize d y) = F.φ hm d y := by
  rw [symmetrize,map_smul,map_sum]
  simp only [F.φ_shuffle hm,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem HeadFace.sym_preimage (F : HeadFace L M b) {δ : Weight n}
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ b))
    {v : M.V} (hv : v ∈ M.weight (frontWeight η (b-d))) :
    ∃ y ∈ L.symWeight d η, F.toHeadMap.layer.φ hm.rational d y = v := by
  obtain ⟨y,hy,rfl⟩ := F.φ_preimage hl hm hv
  exact ⟨_,symmetrize_mem hy,F.toHeadMap.layer.φ_symmetrize hm.rational y⟩

end Upq.Angular.Space
