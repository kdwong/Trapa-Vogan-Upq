import Upq.Aq.SpectrumUnique
import Upq.Aq.CenteredClass
import ClassicalFPP.RelativeLieChain

/-! # Projection onto a generalized infinitesimal character -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq.Pf
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y Z : Representations.{0} G.pair}
  {I J : Columns} {A B : Virtual G} {L E : Multiset ℤ} {U V : SimpleObject G}

/-- All simple constituents with nonzero coefficient have the prescribed
infinitesimal character. The coefficients may be negative. -/
def Supported (A : Virtual G) (L : Multiset ℤ) : Prop :=
  ∀ U : SimpleObject G, A (Quot.mk _ U) ≠ 0 → Spectrum G U.val L

def AtCharacter (G : UnitaryPair p q) (L : Multiset ℤ) (c : Class G) : Prop :=
  ∃ U : SimpleObject G, Quot.mk _ U = c ∧ Spectrum G U.val L

def cut (G : UnitaryPair p q) (L : Multiset ℤ) : Virtual G →+ Virtual G :=
  Finsupp.filterAddHom (AtCharacter G L)

theorem cut_apply (A : Virtual G) (c : Class G) :
    cut G L A c = if AtCharacter G L c then A c else 0 :=
  Finsupp.filter_apply (AtCharacter G L) A c

theorem cut_monotone (G : UnitaryPair p q) (L : Multiset ℤ) : Monotone (cut G L) := by
  intro A B h c
  rw [cut_apply,cut_apply]
  split
  · exact h c
  exact le_rfl

theorem Supported.cut_eq (h : Supported A L) (E : Multiset ℤ) :
    cut G E A = if L = E then A else 0 := by
  ext c
  rw [cut_apply]
  by_cases hc : A c = 0
  · split_ifs <;> simp [hc]
  have hiff : AtCharacter G E c ↔ L = E := by
    constructor
    · rintro ⟨U,rfl,hu⟩
      exact Spectrum.unique U.property.2.1 (h U hc) hu
    rintro rfl
    obtain ⟨U,rfl⟩ := Quot.exists_rep c
    exact ⟨U,rfl,h U hc⟩
  rw [hiff]
  split <;> rfl

theorem monotone_from_simples (F : Virtual G →+ Virtual G)
    (h : ∀ U : SimpleObject G, 0 ≤ F (singletonClass G U)) : Monotone F := by
  refine (monotone_iff_map_nonneg F).mpr fun a ha ↦ ?_
  rw [← a.sum_single,Finsupp.sum,map_sum]
  refine sum_nonneg fun c _ ↦ ?_
  obtain ⟨U,rfl⟩ := Quot.exists_rep c
  simpa only [← map_zsmul,singletonClass,Finsupp.smul_single,smul_eq_mul,mul_one] using
    zsmul_nonneg (h U) (show 0 ≤ a (Quot.mk _ U) from ha _)

section
/-! ## Exterior tensor product and central projection -/

open scoped TensorProduct
variable {δ : ℤ}

def defining (G : UnitaryPair p q) (δ : ℤ) (x : G.g) : Module.End ℂ (Fin (p+q) → ℂ) :=
  if δ = 1 then (G.coords.lie x).mulVecLin else -(G.coords.lie x).transpose.mulVecLin

/-- Tensor the given representation with the exterior power of the
defining representation for δ = 1, or of its dual for δ = -1. -/
def ExteriorTensor (G : UnitaryPair p q) (δ : ℤ) (m : ℕ)
    (X Y : Representations.{0} G.pair) : Prop :=
  ∃ e : (⋀[ℂ]^m (Fin (p+q) → ℂ)) ⊗[ℂ] X.V ≃ₗ[ℂ] Y.V,
    ∀ x v w, Y.action x (e (v ⊗ₜ[ℂ] w)) =
      e ((LieCochain.exteriorAction (defining G δ x) m) v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] X.action x w)

/-- The unprojected tensor operation is specified on every irreducible
module by a composition series in the actual tensor product. -/
structure Exterior (G : UnitaryPair p q) where
  tensor : ℤ → ℕ → Virtual G →+ Virtual G
  factors : ∀ δ, δ = 1 ∨ δ = -1 → ∀ m (U : SimpleObject G),
    ∃ Y, ExteriorTensor G δ m U.val Y ∧ Series G Y (tensor δ m (singletonClass G U))

namespace Exterior
variable (T : Exterior G)

def project (δ : ℤ) : Projectors G := fun m L ↦ (cut G L).comp (T.tensor δ m)

theorem positive (δ : ℤ) (hd : δ = 1 ∨ δ = -1) (m : ℕ) (L : Multiset ℤ) :
    Monotone (T.project δ m L) := by
  apply (cut_monotone G L).comp
  apply monotone_from_simples
  intro U
  obtain ⟨Y,_,hY⟩ := T.factors δ hd m U
  exact hY.nonneg

theorem selected {α : Type} [Fintype α] {P : α → Prop} [DecidablePred P]
    {D : α → Virtual G} {χ : α → Multiset ℤ}
    (h : T.tensor δ n A = ∑ a, if P a then D a else 0)
    (hs : ∀ a, P a → Supported (D a) (χ a)) (E : Multiset ℤ) :
    T.project δ n E A = ∑ a, if P a ∧ χ a = E then D a else 0 := by
  change cut G E (T.tensor δ n A) = _
  rw [h,map_sum]
  apply sum_congr rfl
  intro a _
  by_cases ha : P a
  · rw [if_pos ha,(hs a ha).cut_eq]
    simp only [ha,true_and]
  simp [ha]

end Exterior
end

end Upq.Aq.Pf

end
