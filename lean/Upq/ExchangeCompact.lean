import Upq.ExchangeAxes
import Upq.ExchangeLocal
import Upq.ExchangeValue
import Upq.CompactPicture

/-! # The diagonal compact copy of a complex rank-one factor -/

noncomputable section
open ClassicalFPP Equiv Module
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}

namespace Angular.Transposition

def compactRoot (a : Axes p n) (G : UnitaryPair p n) (M : Representations.{0} G.pair)
    (i j : Fin n) : End ℂ M.V := a.H (G.units M) i j + Axes.D (G.units M) i j

variable (a : Axes p n) (G : UnitaryPair p n) (M : Representations.{0} G.pair)

theorem root_sum (i j : Fin n) :
    Axial.units a G M (pos i) (pos j) + Axial.units a G M (neg i) (neg j) =
      compactRoot a G M i j := by
  have he : Axial.root a G (pos i) (pos j) + Axial.root a G (neg i) (neg j) =
      Axial.E G (Axial.upper a i) (Axial.upper a j) + Axial.E G (.inr i) (.inr j) := by
    rw [Axial.xx,Axial.yy]
    module
  rw [Axial.units,Axial.units,← map_add,he,map_add]; rfl

private theorem preserve {U : Submodule ℂ M.V} (hu : Compact.Stable (G.units M) U)
    (i j : Fin n) (v : M.V) (hv : v ∈ U) : compactRoot a G M i j v ∈ U :=
  U.add_mem (hu (Axial.upper a i) (Axial.upper a j) rfl v hv) (hu (.inr i) (.inr j) rfl v hv)

theorem compact_finite (hn : i ≠ j) (v : M.V) :
    ∃ k : ℕ, (compactRoot a G M i j ^ k) v = 0 := by
  obtain ⟨U,hv,hu,hf⟩ := (G.differential_decomposition M).1.finite v
  refine locally_nilpotent (A := compactRoot a G M i i) ?_ v U hv
    (preserve a G M hu i i) (preserve a G M hu i j)
  intro x
  have hg := Axial.bracket a G M
  have h₁ := hg (pos i) (pos i) (pos i) (pos j) x
  have h₂ := hg (neg i) (neg i) (neg i) (neg j) x
  have h₃ := hg (pos i) (pos i) (neg i) (neg j) x
  have h₄ := hg (neg i) (neg i) (pos i) (pos j) x
  simp [hn] at h₁ h₂ h₃ h₄
  rw [← root_sum,← root_sum]
  simp only [LinearMap.add_apply,map_add,sub_eq_iff_eq_add.mp h₁,sub_eq_iff_eq_add.mp h₂,
    sub_eq_zero.mp h₃,sub_eq_zero.mp h₄]
  abel

variable {M G} {L : Space n} {S : L.V →ₗ[ℂ] M.V}

theorem lower (h : LowerMap L (G.units M) S) (i j : Fin n) (v : L.V) :
    compactRoot a G M i j (S v) = S (L.E i j v) := by
  rw [compactRoot,LinearMap.add_apply,Axes.H,h.fixed,zero_add,Axes.D,h.equiv]

theorem roots (hn : i ≠ j) :
    (lines (p-n) hn).up (Axial.units a G M) = compactRoot a G M i j ∧
    (lines (p-n) hn).down (Axial.units a G M) = compactRoot a G M j i :=
  ⟨root_sum a G M i j,root_sum a G M j i⟩

theorem turned (hn : i ≠ j) :
    (lines (p-n) hn).turn.up (Axial.units a G M) = compactRoot a G M j i ∧
    (lines (p-n) hn).turn.down (Axial.units a G M) = compactRoot a G M i j :=
  ⟨(add_comm _ _).trans (root_sum a G M j i),(add_comm _ _).trans (root_sum a G M i j)⟩

end Angular.Transposition
end Upq
end
