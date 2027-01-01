import Upq.ConeCoupling

/-! # Positivity at the two boundary bidegrees -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

variable {f : V →ₗ[ℂ] ℂ}

theorem Fixed.boundary (hf : Fixed X f) (hc : CompactAction X B) [FiniteDimensional ℂ S]
    (hs : Stable X S) (h : Scalar X S m z)
    {v : V} (hv : v ∈ S) (hn : f v ≠ 0) :
    0 ≤ (z - m^2 + d*m).re ∧
    (z = m^2 + d*m → ∀ i : Fin d, ∀ y ∈ S, f (X i.succ 0 y) = 0) := by
  obtain ⟨x,hx⟩ := (B.restrict S).represent (f.comp S.subtype)
  have hr (y : V) (hy : y ∈ S) : f y = B.H x y := (hx ⟨y,hy⟩).symm
  have hx0 : (x:V) ≠ 0 := by
    intro he
    exact hn (by rw [hr v hv,he,map_zero]; rfl)
  have he (i j : Fin (d+1)) :
      f (X i j (X j i x)) = B.H (X j i x) (X j i x) := by
    rw [hr _ (hs _ _ _ (hs _ _ _ x.property)),hc.adj]
  constructor
  · have hb := congrArg Complex.re (hf.opposite hc hs h x.property)
    rw [hr _ x.property,B.real x.val,two_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← two_mul] at hb
    simp only [he,Complex.re_sum] at hb
    have h₁ : 0 ≤ (z - m^2 + d*m).re * (B.H x x).re := by
      rw [← hb]; exact mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ B.nonneg _)
    exact nonneg_of_mul_nonneg_left h₁ (B.pos _ hx0)
  intro hz i y hy
  have hd := hf.moment hc hs h x.property
  rw [hz,show m^2 + d*m - m^2 - d*m = 0 by ring,zero_mul] at hd
  have hz' := congrArg Complex.re ((mul_eq_zero.mp hd).resolve_left (by norm_num))
  simp only [he,Complex.re_sum,Complex.zero_re] at hz'
  have hh := (sum_eq_zero_iff_of_nonneg (fun (j : Fin d) _ ↦
    B.nonneg (X 0 j.succ x))).mp hz' i (mem_univ _)
  have hi : X 0 i.succ x = 0 := by
    by_contra hne
    exact (B.pos _ hne).ne' hh
  rw [hr _ (hs _ _ _ hy),← hc.adj,hi,map_zero]
  rfl

end Upq.Angular.Cone
end
