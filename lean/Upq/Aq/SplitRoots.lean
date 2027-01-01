import Upq.Aq.ThetaClassification

/-! # Refining a quasisplit Levi to the centralizer of the compact torus -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq.Vogan.Data
variable {p q : ℕ} (D : Data p q)

def gamma (v : D.Index) : ℝ := D.lambda v.1 - D.radial v

def innerGamma (v : D.Index) : ℝ := D.central v.1 - D.radial v

/-- The weight space of the compact torus containing a given
isotropic line. The two lines in a hyperbolic plane have the same
weight. Distinct planes have distinct weights. -/
def cell (v : D.Index) : Fin D.length ×ₗ ℕ :=
  toLex (v.1, min v.2.val v.2.rev.val)

theorem reflected (v : D.Index) : D.radial (D.reflect v) = -D.radial v :=
  BlockInduction.exponent_rev (d := D.datum) v.1 v.2

theorem same_cell (v w : D.Index) :
    D.cell v = D.cell w ↔ v = w ∨ D.reflect v = w := by
  rcases v with ⟨k,i⟩
  rcases w with ⟨l,j⟩
  change toLex (k,min i.val i.rev.val) = toLex (l,min j.val j.rev.val) ↔
    (⟨k,i⟩ : D.Index) = ⟨l,j⟩ ∨ (⟨k,i.rev⟩ : D.Index) = ⟨l,j⟩
  simp only [EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq,Sigma.mk.injEq]
  by_cases h : k = l
  · subst l
    simp only [true_and,heq_eq_eq,Fin.ext_iff,Fin.val_rev]
    omega
  simp [h]

/-- Conditions (9.3a–b) and (9.3g–i) of Adams–van Leeuwen–Trapa–Vogan.
The implication for complex roots is required here even for
nonintegral strictly positive coroot values. -/
structure Refinement : Prop where
  levi : ∀ v w, D.cell v = D.cell w ↔ v = w ∨ D.reflect v = w
  outer : ∀ v w : D.Index, w.1 < v.1 → D.cell w < D.cell v
  imaginary : ∀ v w, D.reflect v = v → D.reflect w = w →
    D.gamma w < D.gamma v → D.cell w < D.cell v
  complex : ∀ v w, D.gamma w < D.gamma v →
    D.gamma (D.reflect w) ≤ D.gamma (D.reflect v) → D.cell w < D.cell v
  inner : ∀ v w : D.Index, w.1 = v.1 → D.innerGamma w < D.innerGamma v →
    D.innerGamma (D.reflect v) < D.innerGamma (D.reflect w)
  real : ∀ v : D.Index, v.2 < v.2.rev → D.innerGamma v ≤ D.innerGamma (D.reflect v)

variable {D}

theorem Standard.refinement (h : D.Standard) : D.Refinement := by
  have ext (v w : D.Index) (h : w.1 < v.1) : D.cell w < D.cell v :=
    Prod.Lex.left _ _ h
  have hc (v w : D.Index) (h₁ : D.gamma w < D.gamma v)
      (h₂ : D.gamma (D.reflect w) ≤ D.gamma (D.reflect v)) : D.cell w < D.cell v := by
    apply ext
    apply h.positive.lt_iff_lt.mp
    rw [gamma,gamma,D.reflected,D.reflected] at h₂
    change D.lambda w.1 - -D.radial w ≤ D.lambda v.1 - -D.radial v at h₂
    unfold gamma at h₁
    linarith
  refine ⟨D.same_cell,ext,?_,hc,?_,?_⟩
  · intro v w hv hw ht
    exact hc v w ht (by rw [hv,hw]; exact ht.le)
  · intro v w he ht
    rw [innerGamma,innerGamma,D.reflected,D.reflected]
    change D.central v.1 - -D.radial v < D.central w.1 - -D.radial w
    simp only [innerGamma,he] at ht ⊢
    linarith
  intro v hv
  rw [innerGamma,innerGamma,D.reflected]
  change D.central v.1 - D.radial v ≤ D.central v.1 - -D.radial v
  have h₁ : v.2.val < min (D.r v.1) (D.s v.1) := by
    have := h.sizes v.1
    rw [Fin.lt_def,Fin.val_rev] at hv
    omega
  have hp : 0 ≤ D.radial v := by
    simp only [radial,dif_pos h₁]
    exact div_nonneg (h.nonnegative _ _) (by norm_num)
  linarith

end Upq.Aq.Vogan.Data
end
