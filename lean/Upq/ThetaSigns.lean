import Upq.ThetaLowest

/-! # Signs on the simple quotient of the full theta lift -/

noncomputable section
open ClassicalFPP
namespace Upq

/-- The pullback by a conjugate-linear map reverses the order of the
arguments. In particular the real values on the diagonal are unchanged. -/
def Sesqui.conjugatePull {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (H : Sesqui W) (f : V →ₗ⋆[ℂ] W) : Sesqui V :=
  ((H.comp f).compl₂ f).flip

namespace ThetaStage
variable {r s : ℕ} {D : Datum} {a b : ℤ} (L : ThetaStage D a b r s)
  (H : L.G.Form L.T) {Q : Shape D.p D.q}

def pull (Q : Shape D.p D.q) := Sesqui.conjugatePull H.toForm (L.vector Q)

theorem pull_diag (Q : Shape D.p D.q) (v : D.Source a b Q) :
    L.pull H Q v v = H.toForm (L.vector Q v) (L.vector Q v) := rfl

theorem simple_of_negative (h : L.Spectrum) (hn : Sesqui.NegativeSquare (L.pull H Q)) :
    Nonempty (L.G.SimpleQuotient L.T) := by
  obtain ⟨x,hx⟩ := hn
  apply L.G.simpleQuotient_of_nontrivial L.T h.hc
  refine nontrivial_of_ne (L.vector Q x) 0 ?_
  intro he
  rw [L.pull_diag,he] at hx
  simp at hx

variable (Y : L.G.SimpleQuotient L.T) (B : L.G.Form Y.Y)
    (he : ∀ v w, B.toForm (Y.map v) (Y.map w) = H.toForm v w)

include he

theorem negative (h : L.Spectrum) (hn : Sesqui.NegativeSquare (L.pull H Q)) :
    L.G.NegativeAt Y.Y B (Q.target r s) := by
  obtain ⟨x,hx⟩ := hn
  refine ⟨Y.map (L.vector Q x),L.G.hw_le Y.Y Y.hc _
    (Y.intertwines.map_highest (L.vec_mem h x)),?_⟩
  rw [he]
  exact hx

theorem positive_highest (h : L.Spectrum) (hp : Sesqui.Positive (L.pull H Q))
    {y : Y.Y.V} (hy : y ∈ L.G.hw Y.Y (Q.target r s)) (hy0 : y ≠ 0) :
    0 < (B.toForm y y).re := by
  obtain ⟨v,hv,rfl⟩ := Y.lift_highest hy
  obtain ⟨x,rfl⟩ := L.vec_onto h hv
  rw [he]
  exact hp x (by intro he; simp [he] at hy0)

theorem nonnegative (h : L.Spectrum) (hp : Sesqui.Positive (L.pull H Q)) :
    L.G.NonnegativeAt Y.Y B (Q.target r s) := by
  apply L.G.nonnegative_of_highest Y.Y Y.hc
  intro y hy
  by_cases h0 : y = 0
  · simp [h0]
  · exact (L.positive_highest H Y B he h hp hy h0).le

theorem positive (h : L.Spectrum) (ho : L.G.Occurs Y.Y (Q.target r s))
    (hp : Sesqui.Positive (L.pull H Q)) : L.G.PositiveAt Y.Y B (Q.target r s) := by
  have hb : B.toForm ≠ 0 := by
    obtain ⟨v,hv,h0⟩ := (L.G.occurs_iff_highest _ Y.hc _).mp ho
    have hpos := L.positive_highest H Y B he h hp hv h0
    intro hB
    simp [hB] at hpos
  exact L.G.positive_at Y.Y B
    (Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible
      L.G.points L.G.separate L.G.real B Y.simple hb) _ (L.nonnegative H Y B he h hp)

end ThetaStage
end Upq
