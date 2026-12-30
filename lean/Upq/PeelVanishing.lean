import Upq.ShiftedHead
import Upq.ExtraCover

/-! # The shifted inverse preserves the kernel of the shorter product -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Space
variable (hl : L.Rational) {N : Space n} (hn : N.Rational) (f : L.Bundle →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.defining.E i j v))
include hl hn hf

theorem peel_opposition (A : Order n) (z : ℝ) (w : (L.power (d+1)).V) :
    A.H (N.power d) (A.fused N z 1 d (L.peel N f d w)) =
      L.peel N f d (A.H (L.power (d+1)) (A.shorter L z d w)) := by
  rw [← L.peel_shorter f hf,opposition_map (hl.power _) (hn.power _) _ (L.peel_equiv N f hf d)]

omit hn hl in
theorem peel_reflects (hi : Function.Injective f) {w : (L.power (d+1)).V}
    (hw : L.peel N f d w ∈ N.symWeight d η) : w ∈ L.tailWeight d η := by
  have hi' := peel_injective (L := L) (N := N) (f := f) hi d
  constructor
  · intro i
    apply hi'
    rw [← L.peel_equiv N f hf,hw.1,map_smul]
  · intro i j hij
    apply hi'
    have he := hw.2 i j hij
    rw [Complex.ofReal_one,one_smul] at he
    rw [peel_swap,he]

end Space
namespace Space.HeadFace
variable (F : L.HeadFace M b) (hl : L.Rational) (hm : M.Rational)
include F hl hm

theorem shifted_preimage {z : ℝ} {w : (L.power (d+1)).V} (hw : w ∈ L.tailWeight d A.γ)
    (hz : A.H (L.power (d+1)) (A.shorter L z d w) = 0) :
    ∃ y ∈ L.tailWeight d A.γ, L.shiftK b d y = w ∧
      A.H (L.power (d+1)) (A.shorter L z d y) = 0 := by
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (F.shift_injective hm d) w
  have he := (L.shiftK_rebase b y).symm.trans (congrArg (L.rebase d) hy)
  have hf := K_equivariant hl (b+1)
  have hi := F.next_injective hm
  refine ⟨y,peel_reflects (N := L.defining) (L.K (b+1)) hf hi (he.symm ▸ rebase_symmetric hw),
    hy,?_⟩
  apply peel_injective (L := L) (N := L.defining) (f := L.K (b+1)) hi d
  rw [← peel_opposition hl hl.defining _ hf,he,rebase,
    peel_opposition hl hl.defining _ (fun _ _ _ ↦ rfl),hz,map_zero,map_zero]

end Space.HeadFace
end Upq.Angular
