import Upq.CompactFace
import Upq.CompactExistence

/-! # Highest weight copies in stable subspaces -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ}

/-- The highest weight copy lies in every stable subspace containing its highest vector. -/
theorem Simple.highestCopy_stable {L N : Space n} {δ : Weight n} (h : L.Simple δ)
    (hN : N.Rational) {y : N.V} (hy : y ∈ N.weight δ) (h0 : y ≠ 0)
    (hk : ∀ i j, i < j → N.E i j y = 0) {S : Submodule ℂ N.V} (hs : N.Stable S) (hm : y ∈ S) :
    ∃ e : Embedding L N, ∀ v, e.f v ∈ S := by
  obtain ⟨e,x,rfl⟩ := External.highestCopy h hN hy h0 hk
  exact ⟨e,h.stable_image e.f e.equiv hs (x := x) (fun hx ↦ h0 (by rw [hx,map_zero])) hm⟩

/-- The weight space of a distinguished coordinate annihilated by a row or column of roots. -/
def extremalSpace (M : Space (n+1)) (D : Module.End ℂ M.V)
    (U : Fin n → Module.End ℂ M.V) (b : ℤ) : Submodule ℂ M.V where
  carrier := {v | D v = (b : ℂ) • v ∧ ∀ i, U i v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    exact ⟨by rw [map_add,hv.1,hw.1,smul_add],fun i ↦ by rw [map_add,hv.2 i,hw.2 i,add_zero]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨by rw [map_smul,hv.1,smul_comm],fun i ↦ by rw [map_smul,hv.2 i,smul_zero]⟩

abbrev corner (M : Space (n+1)) : Space n := M.subrank Fin.castSucc

theorem Rational.corner {M : Space (n+1)} (h : M.Rational) : M.corner.Rational :=
  h.subrank (Fin.castSucc_injective n)

end Upq.Angular.Space
