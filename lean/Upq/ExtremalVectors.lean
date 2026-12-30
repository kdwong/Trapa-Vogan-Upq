import Upq.CompactHighest

/-! # Generating the extremal face from the highest line -/

noncomputable section
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}

def extremal (M : Space (n+1)) (b : ℤ) : Submodule ℂ M.V :=
  M.extremalSpace (M.E (Fin.last n) (Fin.last n)) (fun i ↦ M.E i.castSucc (Fin.last n)) b

theorem Rational.extremal (h : M.Rational) (b : ℤ) : M.corner.Stable (M.extremal b) := by
  intro j k v hv
  change M.E j.castSucc k.castSucc v ∈ _
  constructor
  · have hb := h.bracket (Fin.last n) (Fin.last n) j.castSucc k.castSucc v
    rw [hv.1,map_smul] at hb
    exact sub_eq_zero.mp (by simpa [(Fin.castSucc_ne_last j).symm,(Fin.castSucc_ne_last k).symm] using hb)
  · intro i
    have hb := h.bracket i.castSucc (Fin.last n) j.castSucc k.castSucc v
    rw [hv.2 i,map_zero,sub_zero,hv.2 j] at hb
    simpa [(Fin.castSucc_ne_last j).symm] using hb

theorem Simple.face {δ : Weight n} (h : L.Simple δ) (hM : M.Simple (extendWeight δ b)) :
    Nonempty (L.Face M b) := by
  obtain ⟨y,hy,h0,hk⟩ := hM.highest
  have ht : y ∈ M.corner.weight δ := fun i ↦ by simpa using hy i.castSucc
  have hs : y ∈ M.extremal b :=
    ⟨by simpa using hy (Fin.last n),fun i ↦ hk _ _ (Fin.castSucc_lt_last i)⟩
  obtain ⟨e,ha⟩ := h.highestCopy_stable hM.rational.corner ht h0
    (fun i j hij ↦ hk _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)) (hM.rational.extremal b) hs
  exact ⟨e.f,e.isometry,e.equiv,fun v ↦ (ha v).1,fun i v ↦ (ha v).2 i⟩

theorem Simple.extend {δ : Weight n} (h : L.Simple δ) (hb : ∀ i, b ≤ δ i) :
    ∃ M : Space (n+1), M.Simple (extendWeight δ b) ∧ Nonempty (L.Face M b) := by
  obtain ⟨M,hm⟩ := External.simple (extend_antitone h.dominant hb)
  exact ⟨M,hm,h.face hm⟩

end Upq.Angular.Space
