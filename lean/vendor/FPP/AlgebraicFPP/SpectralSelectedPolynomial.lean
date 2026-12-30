import AlgebraicFPP.SpectralBlockTrace

/-! Restriction of a selecting polynomial through a higher block. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial

namespace Block

/-- Vanishing on both rows and the trace of the divided difference
in the row to be raised. -/
def Absent (B : Block) (s : ℝ) (f : ℝ[X]) : Prop :=
  ∃ v : ℝ, 0 ≤ v ∧ ∀ p : ℝ[X],
    B.src (f*p) = 0 ∧ B.dst (f*p) = 0 ∧ B.square (f*p) = 0 ∧
      B.dst (divided s (f*p)) = v * (f*p).eval s

def Selects (B : Block) (s : ℝ) (f : ℝ[X]) : Prop :=
  (∀ p : ℝ[X], B.src (f*p) = p.eval s * B.src f) ∧
    0 ≤ B.src f * f.eval s ∧ ∀ p : ℝ[X], p.eval s ≠ 0 → 0 < B.square (f*p)

variable {B : Block} {s : ℝ} {f : ℝ[X]}

theorem Above.polynomial (h : B.Above s) :
    ∃ d : ℝ[X], 0 < d.eval s ∧ 0 < (reduceBy B.trace d).eval s ∧
      (∀ p, reduceBy B.trace (d*p) = reduceBy B.trace d * p) ∧
      ∀ g, B.Absent s (d*g) := by
  obtain ⟨d,u,v,hd,_,hv,hu,h⟩ := h
  have e : (reduceBy B.trace d).eval s = (1-(u+v))*d.eval s := by
    obtain ⟨_,_,_,hs,ht⟩ := h d dvd_rfl
    rw [eval_reduceBy,trace,LinearMap.add_apply,hs,ht]
    ring
  refine ⟨d,hd,e.symm ▸ mul_pos (sub_pos.mpr hu) hd,reduceBy_mul ?_,?_⟩
  · intro p
    obtain ⟨hs,ht,_⟩ := h (d*p) (dvd_mul_right _ _)
    rw [trace,LinearMap.add_apply,hs,ht,add_zero]
  intro g
  refine ⟨v,hv,fun p ↦ ?_⟩
  obtain ⟨hs,ht,hq,_,he⟩ := h (d*g*p) (by rw [mul_assoc]; exact dvd_mul_right _ _)
  exact ⟨hs,ht,hq,he⟩

variable {d : ℝ[X]} {t : ℝ[X] →ₗ[ℝ] ℝ}

theorem Selects.restrict (h : B.Selects s f)
    (hd : 0 < d.eval s) (ht : 0 < (reduceBy t d).eval s)
    (he : ∀ p, reduceBy t (d*p) = reduceBy t d * p) :
    (B.reduction t).Selects s (d*f) := by
  obtain ⟨hs,hp,hq⟩ := h
  have hr (p) : reduceBy t (d*f*p) = f*(reduceBy t d*p) := by
    rw [mul_assoc,he]
    ring
  constructor
  · intro p
    change B.src (reduceBy t (d*f*p)) = p.eval s * B.src (reduceBy t (d*f))
    rw [hr,hs,he,mul_comm (reduceBy t d) f,hs,eval_mul]
    ring
  constructor
  · change 0 ≤ B.src (reduceBy t (d*f)) * _
    rw [he,mul_comm (reduceBy t d) f,hs,eval_mul]
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_pos ht hd).le hp
  intro p h'
  change 0 < B.square (reduceBy t (d*f*p))
  rw [hr]
  exact hq _ (by rw [eval_mul]; exact mul_ne_zero ht.ne' h')

theorem Absent.restrict (h : B.Absent s f)
    (hd : 0 < d.eval s) (ht : 0 < (reduceBy t d).eval s)
    (he : ∀ p, reduceBy t (d*p) = reduceBy t d * p) :
    (B.reduction t).Absent s (d*f) := by
  obtain ⟨v,hv,h⟩ := h
  refine ⟨v * (reduceBy t d).eval s / d.eval s,div_nonneg (mul_nonneg hv ht.le) hd.le,?_⟩
  intro p
  have hr : reduceBy t (d*f*p) = f*(reduceBy t d*p) := by
    rw [mul_assoc,he]
    ring
  obtain ⟨hs,ht',hq,hv'⟩ := h (reduceBy t d*p)
  simp only [reduction,LinearMap.comp_apply,reduceBy_divided,hr,hs,ht',hq,hv',
    true_and,eval_mul]
  field_simp
  <;> ring

end Block

end SpectralPolynomial

end ClassicalFPP
