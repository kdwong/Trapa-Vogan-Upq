import Upq.HeadMap
import Upq.CompactHighest

/-! # The extremal subspace of maximal first coordinate -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {b : ℤ}

abbrev tailSpace (M : Space (n+1)) : Space n := M.subrank Fin.succ

variable {M : Space (n+1)}

theorem Rational.tailSpace (h : M.Rational) : M.tailSpace.Rational :=
  h.subrank (Fin.succ_injective n)

structure HeadFace (L : Space n) (M : Space (n+1)) (b : ℤ) extends L.HeadMap M b where
  isometry : ∀ x y, ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ

def maximalHead (M : Space (n+1)) (b : ℤ) : Submodule ℂ M.V :=
  M.extremalSpace (M.E 0 0) (fun i ↦ M.E 0 i.succ) b

theorem Rational.maximalHead (h : M.Rational) (b : ℤ) : M.tailSpace.Stable (M.maximalHead b) := by
  intro j k v hv
  change M.E j.succ k.succ v ∈ _
  constructor
  · have hb := h.bracket 0 0 j.succ k.succ v
    rw [hv.1,map_smul] at hb
    exact sub_eq_zero.mp (by simpa [(Fin.succ_ne_zero j).symm,(Fin.succ_ne_zero k).symm] using hb)
  · intro i
    have hb := h.bracket 0 i.succ j.succ k.succ v
    rw [hv.2 i,map_zero,sub_zero,hv.2 k] at hb
    simpa [(Fin.succ_ne_zero k).symm] using hb

theorem Simple.headFace {δ : Weight n} (h : L.Simple δ) (hM : M.Simple (frontWeight δ b)) :
    Nonempty (L.HeadFace M b) := by
  obtain ⟨y,hy,h0,hk⟩ := hM.highest
  have ht : y ∈ M.tailSpace.weight δ := fun i ↦ by simpa using hy i.succ
  have hs : y ∈ M.maximalHead b :=
    ⟨by simpa using hy 0,fun i ↦ hk _ _ (Fin.succ_pos i)⟩
  obtain ⟨e,ha⟩ := h.highestCopy_stable hM.rational.tailSpace ht h0
    (fun i j hij ↦ hk _ _ (Fin.succ_lt_succ_iff.mpr hij)) (hM.rational.maximalHead b) hs
  exact ⟨⟨⟨e.f,e.equiv,fun v ↦ (ha v).1,fun i v ↦ (ha v).2 i⟩,e.isometry⟩⟩

theorem Simple.extendHead {δ : Weight n} (h : L.Simple δ) (hb : ∀ i, δ i ≤ b) :
    ∃ M : Space (n+1), M.Simple (frontWeight δ b) ∧ Nonempty (L.HeadFace M b) := by
  obtain ⟨M,hm⟩ := External.simple (front_antitone h.dominant hb)
  exact ⟨M,hm,h.headFace hm⟩

end Upq.Angular.Space
