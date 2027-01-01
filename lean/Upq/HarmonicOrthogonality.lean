import Upq.HarmonicSummand

/-! # Normalization of the compact invariant tensors -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Stage
variable (F : Stage S r s)
variable {F} (A : F.Actions)

namespace Actions
open scoped TensorProduct
variable {A} {Q : Shape D.p D.q}
namespace Frames
variable (b₀ : A.Frames a b Q) (i : D.Summand a b Q) (ha : A.Unitary)

/-- The unnormalized invariant has squared length multiplied by
the dimension of its simple compact type. -/
abbrev scale : ℂ := (Real.sqrt (b₀.dim i) : ℝ)

theorem scale_sq : b₀.scale i * b₀.scale i = (b₀.dim i : ℂ) := by
  rw [scale,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

theorem scale_real : conj (b₀.scale i) = b₀.scale i := Complex.conj_ofReal _

include ha
theorem scale_ne : b₀.scale i ≠ 0 := by
  have h : (b₀.dim i : ℂ) ≠ 0 := by exact_mod_cast (b₀.dim_pos i ha).ne'
  rw [← b₀.scale_sq] at h
  exact left_ne_zero_of_mul h

def image (x : highest D.unitAction i.1.val) : Harmonic F.W Q :=
  (b₀.exists_tensor i ha ((b₀.scale i)⁻¹ • x)).choose

theorem image_mem (x : highest D.unitAction i.1.val) :
    F.ι (b₀.image i ha x).val ∈ F.tensors (b₀.summand i) :=
  (b₀.exists_tensor i ha _).choose_spec.1

theorem diagonal (x : highest D.unitAction i.1.val) :
    b₀.coordinate i ha (b₀.image i ha x) = (b₀.scale i)⁻¹ • x :=
  (b₀.exists_tensor i ha _).choose_spec.2

theorem outside {k : D.Summand a b Q} (h : i ≠ k) (x : highest D.unitAction i.1.val) :
    b₀.coordinate k ha (b₀.image i ha x) = 0 :=
  b₀.off i ha (b₀.image_mem i ha x) h

def embedding : highest D.unitAction i.1.val →ₗ⋆[ℂ] Harmonic F.W Q where
  toFun := b₀.image i ha
  map_add' x y := by
    apply b₀.ext ha
    intro k
    rw [map_add]
    by_cases h : i = k
    · subst k
      rw [b₀.diagonal,b₀.diagonal,b₀.diagonal,smul_add]
    rw [b₀.outside i ha h,b₀.outside i ha h,b₀.outside i ha h,add_zero]
  map_smul' c x := by
    apply b₀.ext ha
    intro k
    rw [map_smulₛₗ,starRingEnd_self_apply]
    by_cases h : i = k
    · subst k
      rw [b₀.diagonal,b₀.diagonal,smul_comm]
    rw [b₀.outside i ha h,b₀.outside i ha h,smul_zero]

theorem isometry (x y : highest D.unitAction i.1.val) :
    F.m (b₀.image i ha y).val (b₀.image i ha x).val = D.H.toForm x.val y.val := by
  rw [b₀.metric i ha (b₀.image_mem i ha x),b₀.diagonal,b₀.diagonal,← b₀.scale_sq]
  simp only [Submodule.coe_smul_of_tower,map_smulₛₗ,LinearMap.smul_apply,map_inv₀,
    b₀.scale_real,RingHom.id_apply,smul_eq_mul]
  have := b₀.scale_ne i ha
  field_simp

theorem different {k : D.Summand a b Q} (h : i ≠ k) (x : highest D.unitAction i.1.val)
    (y : highest D.unitAction k.1.val) :
    F.m (b₀.image i ha x).val (b₀.image k ha y).val = 0 := by
  rw [b₀.metric k ha (b₀.image_mem k ha y),b₀.outside i ha h]
  simp

theorem sum_coordinate (x : D.Source a b Q) :
    b₀.coordinate i ha (∑ k, b₀.embedding k ha (x k)) = (b₀.scale i)⁻¹ • x i := by
  rw [map_sum,Finset.sum_eq_single i]
  · exact b₀.diagonal i ha _
  · exact fun k _ h ↦ b₀.outside k ha h _
  · simp

theorem unique_sum (z : Harmonic F.W Q) :
    ∃! x : D.Source a b Q, ∑ k, b₀.embedding k ha (x k) = z := by
  refine ⟨fun k ↦ b₀.scale k • b₀.coordinate k ha z,?_,?_⟩
  · apply b₀.ext ha
    intro k
    rw [b₀.sum_coordinate,inv_smul_smul₀ (b₀.scale_ne k ha)]
  intro x hx
  funext k
  rw [← hx,b₀.sum_coordinate,smul_inv_smul₀ (b₀.scale_ne k ha)]

end Frames

theorem schur (ha : A.Unitary) (hc : ∀ Q, A.Cauchy a b Q) :
    (F.fock a b).SchurDecomposition := by
  intro Q
  let e := (hc Q).frames ha
  exact ⟨fun i ↦ e.embedding i ha,e.unique_sum ha,fun i ↦ e.isometry i ha,
    fun i _ h ↦ e.different i ha h⟩

end Actions
end Stage
end Upq.Oscillator
end
