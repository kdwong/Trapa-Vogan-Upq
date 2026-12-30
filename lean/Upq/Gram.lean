import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-! # Hermitian forms on the span of a family with factored pairings -/

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace Upq

abbrev Sesqui (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

namespace Sesqui
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] (H : Sesqui V)

theorem nonneg (h : H.IsSymm) (x : V) (hx : 0 ≤ (H x x).re) : 0 ≤ H x x := by
  exact Complex.nonneg_iff.mpr ⟨hx,(Complex.conj_eq_iff_im.mp (h.eq x x)).symm⟩

variable {ι : Type*}

def gram (x : ι → V) : Matrix ι ι ℂ := Matrix.of fun i j ↦ H (x i) (x j)

@[simp] theorem gram_apply (x : ι → V) (i j : ι) :
    H.gram x i j = H (x i) (x j) := rfl

theorem gram_hermitian (h : H.IsSymm) (x : ι → V) : (H.gram x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j ↦ h.eq (x j) (x i)

theorem gram_form [Fintype ι] (x : ι → V) (c : ι → ℂ) :
    star c ⬝ᵥ (H.gram x) *ᵥ c = H (∑ i, c i • x i) (∑ i, c i • x i) := by
  simp only [dotProduct, mulVec, Pi.star_apply, gram_apply, map_sum, map_smulₛₗ,
    RingHom.id_apply, mul_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ac_rfl

theorem gram_pos [Fintype ι] (h : H.IsSymm) (x : ι → V)
    (hp : ∀ c : ι → ℂ, 0 ≤ (H (∑ i, c i • x i) (∑ i, c i • x i)).re) :
    (H.gram x).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (H.gram_hermitian h x) (fun c ↦ ?_)
  rw [H.gram_form]
  exact H.nonneg h _ (hp c)

theorem gram_product [Fintype ι] (x y z : ι → V)
    (hx : (H.gram x).PosSemidef) (hy : (H.gram y).PosSemidef)
    (hz : ∀ i j, H (z i) (z j) = H (x i) (x j) * H (y i) (y j)) (c : ι → ℂ) :
    0 ≤ (H (∑ i, c i • z i) (∑ i, c i • z i)).re := by
  have he : H.gram z = H.gram x ⊙ H.gram y := Matrix.ext fun i j ↦ hz i j
  rw [← H.gram_form, he]
  exact (Complex.nonneg_iff.mp ((hx.hadamard hy).dotProduct_mulVec_nonneg c)).1

theorem positive_on_span (x y z : ι → V)
    (hx : ∀ {κ : Type u} [Fintype κ] (f : κ → ι), (H.gram (x ∘ f)).PosSemidef)
    (hy : ∀ {κ : Type u} [Fintype κ] (f : κ → ι), (H.gram (y ∘ f)).PosSemidef)
    (hz : ∀ i j, H (z i) (z j) = H (x i) (x j) * H (y i) (y j))
    (v : V) (hv : v ∈ Submodule.span ℂ (Set.range z)) : 0 ≤ (H v v).re := by
  classical
  obtain ⟨c,t,ht,-,hc⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hv
  have hex (u : ↥t) : ∃ i, z i = u.val := ht u.property
  choose f hf using hex
  have he : ∑ i : ↥t, c i.val • z (f i) = v := by
    simp_rw [hf]
    exact (sum_finset_coe (fun i ↦ c i • i) t).trans hc
  rw [← he]
  exact H.gram_product (x ∘ f) (y ∘ f) (z ∘ f) (hx f) (hy f)
    (fun i j ↦ hz (f i) (f j)) (fun i ↦ c i.val)

end Sesqui
end Upq
