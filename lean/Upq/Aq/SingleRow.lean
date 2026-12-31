import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # Degeneration of a first-quadrant cohomological spectral sequence -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Upq.Aq.FirstQuadrant
variable {C : Type*} [Category* C] [Abelian C]
  {E : E₂CohomologicalSpectralSequenceNat C} {H : ℕ → C}

/-- In total degree n both adjacent differentials vanish from page n+2
onwards. Convergence means that this page gives the successive quotients
of a finite decreasing filtration of the abutment. -/
def Abuts (E : E₂CohomologicalSpectralSequenceNat C) (H : ℕ → C) : Prop :=
  ∀ n : ℕ, ∃ F : ℕ → C, Nonempty (H n ≅ F 0) ∧ IsZero (F (n+1)) ∧
    ∀ i ≤ n, ∃ (f : F (i+1) ⟶ F i)
      (g : F i ⟶ (E.page (n+2)).X (i,n-i)) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact

def OneRow (E : E₂CohomologicalSpectralSequenceNat C) (b : ℕ) : Prop :=
  ∀ i j : ℕ, j ≠ b → IsZero ((E.page 2).X (i,j))

namespace OneRow
variable {b : ℕ} (h : OneRow E b)
include h

theorem off (m : ℕ) (i j : ℕ) (hj : j ≠ b) :
    IsZero ((E.page (m+2)).X (i,j)) := by
  induction m with
  | zero => simpa using h i j hj
  | succ m ih =>
    exact IsZero.of_iso (((E.page (m+2)).sc (i,j)).isZero_homology_of_isZero_X₂ ih)
      (E.iso (m+2) (↑(m+1 : ℕ)+2) (i,j)).symm

theorem zero (m : ℕ) (i j : ℕ × ℕ) : (E.page (m+2)).d i j = 0 := by
  by_cases hi : i.2 = b
  · by_cases hj : j.2 = b
    · apply HomologicalComplex.shape
      rw [ComplexShape.spectralSequenceNat_rel_iff]
      omega
    exact (h.off m _ _ hj).eq_of_tgt _ _
  exact (h.off m _ _ hi).eq_of_src _ _

theorem persists (m a : ℕ) : Nonempty ((E.page (m+2)).X (a,b) ≅ (E.page 2).X (a,b)) := by
  induction m with
  | zero => exact ⟨E.pageXIsoOfEq (a,b) _ _⟩
  | succ m ih =>
    let K := E.page (m+2)
    let S := K.sc (a,b)
    have hf : S.f = 0 := h.zero m _ _
    have hg : S.g = 0 := h.zero m _ _
    obtain ⟨e⟩ := ih
    exact ⟨(E.iso (m+2) (↑(m+1 : ℕ)+2) (a,b)).symm ≪≫
      (ShortComplex.HomologyData.ofZeros S hf hg).left.homologyIso ≪≫ e⟩

theorem collapse (hs : Abuts E H) (a : ℕ) : Nonempty (H (a+b) ≅ (E.page 2).X (a,b)) := by
  obtain ⟨F,⟨hF⟩,hend,hm⟩ := hs (a+b)
  have step (i : ℕ) (hi : i ≤ a+b) (hne : i ≠ a) : Nonempty (F i ≅ F (i+1)) := by
    obtain ⟨f,g,w,he⟩ := hm i hi
    have : IsIso f := he.isIso_f_iff.mpr (h.off (a+b) i (a+b-i) (by omega))
    exact ⟨(asIso f).symm⟩
  have first (i : ℕ) (hi : i ≤ a) : Nonempty (F 0 ≅ F i) := by
    induction i with
    | zero => exact ⟨Iso.refl _⟩
    | succ i ih =>
      obtain ⟨e⟩ := ih (by omega)
      obtain ⟨e'⟩ := step i (by omega) (by omega)
      exact ⟨e ≪≫ e'⟩
  have last (i : ℕ) (hi : a < i) (hn : i ≤ a+b+1) : IsZero (F i) := by
    induction hn using Nat.decreasingInduction with
    | self => exact hend
    | of_succ i hi' ih =>
      obtain ⟨e⟩ := step i (by omega) (by omega)
      exact IsZero.of_iso (ih (by omega)) e
  obtain ⟨f,g,w,he⟩ := hm a (by omega)
  have : IsIso g := he.isIso_g_iff.mpr (last (a+1) (by omega) (by omega))
  obtain ⟨e⟩ := first a le_rfl
  obtain ⟨u⟩ := h.persists (a+b) a
  have j : Nonempty (F a ≅ (E.page (↑(a+b : ℕ)+2)).X (a,b)) := by
    simpa only [Nat.add_sub_cancel_left] using (show Nonempty (F a ≅ _) from ⟨asIso g⟩)
  exact ⟨hF ≪≫ e ≪≫ j.some ≪≫ u⟩

end OneRow
end Upq.Aq.FirstQuadrant
end
