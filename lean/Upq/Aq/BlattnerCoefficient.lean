import Upq.Aq.LowerCharacter

/-! # The algebraic Blattner coefficient and the compact Euler integral -/

noncomputable section
open Finset Equiv Filter
open scoped Classical
namespace Upq.Aq.Pf.Refine
variable {p q : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  (C : α → ℤ) (B : Fin q → ℤ)

variable {G : UnitaryPair p q}

/-- Pair the inducing character with the dual compact type, the compact
denominators and the partition function of the noncompact radical. -/
def blattnerCoefficient (e : α ≃ Fin p) (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :=
  rootPartition C B (F * compact C B e * (dualUpper e q (enum u) * upperDual e q) *
    lowerFactors α q * lowerCharacter α q E)

theorem finitePairing_stable (L : (Torus q → ℂ) →ₗ[ℂ] ℂ) (h : Extracts L)
    (e : α ≃ Fin p) (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :
    ∀ᶠ n : ℕ in atTop, finitePairing C B L n e u E F = blattnerCoefficient C B e u E F := by
  unfold blattnerCoefficient
  apply Eventually.mono (constant_stable C B L h _)
  intro n hn
  rw [← hn,finitePairing]
  congr 1
  funext Y
  rw [lowerCharacter_apply,lowerFactors_apply,← lower_split B,← upper_split C]
  rw [show F * compact C B e * upperPart C e q true *
    (dualUpper e q (enum u) * upperPart C e q false) =
    F * compact C B e * (dualUpper e q (enum u) *
      (upperPart C e q true * upperPart C e q false)) by ring]
  ring

/-- Generalized Blattner formula for a finite-dimensional inducing type. -/
structure BlattnerFormula (G : UnitaryPair p q) (V : EulerMap G) : Prop where
  compact : ∀ {J : Columns}, Signature J p q →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α ⊕ Fin q ≃ β) (v : β → Cell),
      enum (aboveSlots R v) = opens 0 J → enum (belowSlots R v) = closes 0 J →
      Monotone (belowSlots R v) → (enum v).Nodup →
      ∀ (e : α ≃ Fin p), (∀ i j, e i ≤ e j → aboveSlots R v i ≤ aboveSlots R v j) →
      ∃ (π : Perm β) (W : Multiset (Weight α q)),
        Weyl R v e π W ∧
        ∀ u : α → ℤ, decreasing e u → ∀ E : Multiset ℤ, E.card = q →
          blattnerCoefficient (aboveSlots R v) (belowSlots R v) e u E (character W) =
          (sizeWeyl J : ℂ) *
            (mult G (enum u) E (V (opens 0 J) (closes 0 J) (enum v)) : ℂ)

theorem BlattnerFormula.trace {V : EulerMap G} (h : BlattnerFormula G V) : TraceFormula G V := by
  refine ⟨?_⟩
  intro J hs α β _ _ _ _ R v hu hd ha hn e he
  obtain ⟨π,W,hw,ht⟩ := h.compact hs R v hu hd ha hn e he
  refine ⟨π,W,hw,?_⟩
  intro u hm E hE
  rw [← seriesPairing_eq _ _ ha]
  exact tendsto_nhds_unique (seriesPairing_limit _ _ _ (radii_separate _ _ ha) e u E (character W))
    (tendsto_const_nhds.congr' (by
      filter_upwards [finitePairing_stable (aboveSlots R v) (belowSlots R v) _
        (extracts_ct q) e u E (character W)] with n hst
      rw [← ht u hm E hE,← hst,finitePairing_eq _ _ _ (radii_separate _ _ ha)]))

end Upq.Aq.Pf.Refine

end
