import ClassicalFPP.PairKernels
import Upq.ParabolicParameters

/-! # Identifying the quotient in Section 5.1 -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule CategoryTheory
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T X : Representations.{0} G.pair}

theorem UnitaryPair.some_quotient (hc : T.IsHarishChandra) {μ : Dominant p n}
    (ho : G.Occurs T μ) : Nonempty (G.SimpleQuotient T) := by
  obtain ⟨x,_,hx⟩ := G.exists_vector_of_occurs T ho
  exact G.simpleQuotient_of_nontrivial T hc (nontrivial_of_ne x 0 hx)

/-- The lowest compact type survives in every simple quotient. -/
theorem UnitaryPair.Flag.lowest_quotients {d : ℕ} {γ : Weight n} {ν : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (F : G.Flag T γ ν σ) (hp : p = n+d)
    (ha : Antitone γ) (hb : ∀ i, |γ i| ≤ (d:ℤ)) (hν : ∀ i, 0 ≤ ν i) (hs : Antitone (ν ∘ σ)) :
    ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p ha) := by
  obtain ⟨B⟩ := UpperBlocks.exists_of_bound hp ha hb
  obtain ⟨T₀,⟨F₀⟩⟩ := Upq.External.flag G (by omega) γ 0 σ
  have hr := funext B.residual_eq
  have htop : (dominantLower p ha).val.top = B.top := funext fun i ↦ (B.top_eq hb i).symm
  have hbot : (dominantLower p ha).val.bottom = B.bottom := funext fun i ↦ (B.bottom_eq hb i).symm
  obtain ⟨hi,hl⟩ := Upq.External.temperedBlocks G B hr (dominantLower p ha) htop hbot T₀ σ F₀
  exact Upq.External.blockLowestInQuotient G hν hs T₀ T F₀ F hi _ hl B hr htop hbot

/-- Replacing the target of a simple quotient by an isomorphic module. -/
def UnitaryPair.SimpleQuotient.replace (Z : G.SimpleQuotient T) (e : Z.Y ≅ X)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) : G.SimpleQuotient T where
  Y := X
  hc := hc
  simple := hi
  projection := Z.projection ≫ e.hom
  onto := (Representations.surjective_of_epi e.hom).comp Z.onto

namespace Datum
variable {D : Datum} {γ : Angular.Weight D.q} {ν : Fin D.q → ℝ}

theorem Parameters.quotient (h : D.Parameters γ ν) (hp : D.q ≤ D.p) (ha : Antitone γ)
    (hb : ∀ i, |γ i| ≤ ((D.p-D.q : ℕ) : ℤ)) (he : D.τ.val = lowerType D.p γ)
    {A : Order D.q} {R : Rows} (hA : A.Presents R) (hw : characters γ A.ν = characters γ ν)
    {M : Representations.{0} D.G.pair} (hM : D.G.Flag M γ A.ν A.σ)
    (ho : D.G.Occurs M D.τ) :
    (∀ Z : D.G.SimpleQuotient M, D.G.Occurs Z.Y D.τ) ∧
    ∃ Y : D.G.SimpleQuotient M, Y.Y = D.X := by
  have hs := hM.lowest_quotients (show D.p = D.q+(D.p-D.q) by omega) ha hb A.nonnegative hA.2.2
  rw [← show D.τ = dominantLower D.p ha from Subtype.ext he] at hs
  obtain ⟨Z⟩ := UnitaryPair.some_quotient hM.hc ho
  obtain ⟨e⟩ := h.constituent A.ν hw A.σ hA.2.2 M hM Z (hs Z)
  exact ⟨hs,Z.replace e D.hc D.irr,rfl⟩

end Datum
end Upq
