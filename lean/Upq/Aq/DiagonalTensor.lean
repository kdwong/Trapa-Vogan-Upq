import Upq.Aq.RealStandard

/-! # The diagonal tensor action on the inducing and compact modules -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

open TensorProduct
variable {ι : Type} [DecidableEq ι] {A : Operators ι V} {B : Operators ι U}

def together (A : Operators ι V) (B : Operators ι U) : Operators ι (V ⊗[ℂ] U) :=
  fun i j ↦ (A i j).rTensor U + (B i j).lTensor V

omit [DecidableEq ι] in
theorem together_apply (A : Operators ι V) (B : Operators ι U) (i j v w) :
    together A B i j (v ⊗ₜ[ℂ] w) = A i j v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] B i j w := rfl

theorem together_bracket (i j k l : ι)
    (ha : ∀ v, A i j (A k l v) - A k l (A i j v) =
      (if j = k then A i l v else 0) - (if i = l then A k j v else 0))
    (hb : ∀ w, B i j (B k l w) - B k l (B i j w) =
      (if j = k then B i l w else 0) - (if i = l then B k j w else 0)) (z) :
    together A B i j (together A B k l z) - together A B k l (together A B i j z) =
      (if j = k then together A B i l z else 0) - (if i = l then together A B k j z else 0) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,add_sub_add_comm,hx,hy]
    split_ifs <;> abel
  | tmul v w =>
    simp only [together_apply,map_add]
    have e := congrArg (fun x ↦ x ⊗ₜ[ℂ] w) (ha v)
    have f := congrArg (fun y ↦ v ⊗ₜ[ℂ] y) (hb w)
    simp only [sub_tmul,tmul_sub] at e f
    split_ifs at * <;> (try simp only [zero_tmul,tmul_zero] at e f) <;>
      rw [sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp f] <;> abel

omit [DecidableEq ι] in
theorem together_span
    (ha : ∀ v, v ∈ Submodule.span ℂ {u | ∃ a : ι → ℤ, ∀ i, A i i u = (a i : ℂ) • u})
    (hb : ∀ v, v ∈ Submodule.span ℂ {u | ∃ a : ι → ℤ, ∀ i, B i i u = (a i : ℂ) • u}) (z) :
    z ∈ Submodule.span ℂ {y | ∃ a : ι → ℤ, ∀ i, together A B i i y = (a i : ℂ) • y} := by
  have h := Submodule.map₂_span_span ℂ (mk ℂ V U)
    {u | ∃ a : ι → ℤ, ∀ i, A i i u = (a i : ℂ) • u}
    {u | ∃ a : ι → ℤ, ∀ i, B i i u = (a i : ℂ) • u}
  rw [Submodule.eq_top_iff'.mpr ha,Submodule.eq_top_iff'.mpr hb,
    map₂_mk_top_top_eq_top] at h
  refine Submodule.span_mono ?_ (h ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ _)))
  rintro _ ⟨v,⟨a,hv⟩,w,⟨b,hw⟩,rfl⟩
  refine ⟨a+b,fun i ↦ ?_⟩
  simp [together_apply,hv,hw,smul_tmul,add_smul]

theorem rational_together [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
    {E : Compact.Action p q V} {F : Compact.Action p q U}
    (he : Compact.Rational E) (hf : Compact.Rational F) : Compact.Rational (together E F) :=
  ⟨fun i j k l e f ↦ together_bracket i j k l (he.bracket i j k l e f) (hf.bracket i j k l e f),
    fun _ ↦ ⟨⊤,Submodule.mem_top,fun _ _ _ _ _ ↦ Submodule.mem_top,inferInstance⟩,
    together_span he.integral hf.integral⟩


end Upq.Aq.Pf.Isotropic
end
