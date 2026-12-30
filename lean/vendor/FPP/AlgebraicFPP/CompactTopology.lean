import AlgebraicFPP.CompactRealization
import ClassicalFPP.ComplexPointFamily
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Bases

/-! Finiteness and connectedness properties of the coordinate algebra of
a compact group of real points. -/

noncomputable section
open scoped TensorProduct
namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule WithConv
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (C : CompactRealization A)
local notation "B" => ℂ ⊗[ℝ] A

/-- Every regular idempotent is constant on a connected compact real form. -/
theorem connected [ConnectedSpace C.K] (e : B) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  let f : C.K → ℂ := fun k ↦ complexPoint A (C.point k).ofConv e
  have hv (k : C.K) : f k = 0 ∨ f k = 1 := by
    have h : f k * f k = f k := (map_mul (complexPoint A (C.point k).ofConv) e e).symm.trans
      (congrArg (complexPoint A (C.point k).ofConv) he)
    exact mul_eq_zero.mp (show f k * (f k - 1) = 0 by rw [mul_sub,mul_one,h,sub_self]) |>.imp_right sub_eq_zero.mp
  have hs : Set.range f ⊆ ({0,1} : Set ℂ) := by
    rintro _ ⟨k,rfl⟩
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hv k
  have ht : (Set.range f).Subsingleton :=
    (isPreconnected_range (show Continuous f from C.regular e)).isDiscrete_iff_subsingleton.mp
      ((Set.finite_singleton (1 : ℂ)).insert 0 |>.subset hs).isDiscrete
  have h (k : C.K) : f k = f 1 := ht ⟨k,rfl⟩ ⟨1,rfl⟩
  rcases hv 1 with h₀ | h₁
  · left
    exact C.separating _ _ fun k ↦ (h k).trans (h₀.trans (map_zero _).symm)
  right
  exact C.separating _ _ fun k ↦ (h k).trans (h₁.trans (map_one _).symm)

/-- A finite family of generating regular functions embeds the compact
group in a finite-dimensional complex vector space. -/
theorem secondCountable [Algebra.FiniteType ℂ (B)] (hi : Function.Injective C.point) :
    SecondCountableTopology C.K := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := (B))
  let F : C.K → s → ℂ := fun k a ↦ complexPoint A (C.point k).ofConv a.val
  have hc : Continuous F := continuous_pi fun a ↦ C.regular a.val
  have hf : Function.Injective F := by
    intro k l h
    let p := complexPoint A (C.point k).ofConv
    let q := complexPoint A (C.point l).ofConv
    have he (a : B) : p a = q a := by
      have ha : a ∈ Algebra.adjoin ℂ (s : Set (B)) := by rw [hs]; trivial
      induction ha using Algebra.adjoin_induction with
      | mem a ha => exact congrFun h ⟨a,ha⟩
      | algebraMap a => rw [AlgHom.commutes,AlgHom.commutes]
      | add _ _ _ _ hb hc => rw [map_add,map_add,hb,hc]
      | mul _ _ _ _ hb hc => rw [map_mul,map_mul,hb,hc]
    apply hi
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    apply Complex.ofReal_injective
    simpa only [p,q,complexPoint_tmul,one_mul] using he (1 ⊗ₜ[ℝ] a)
  exact (hc.isClosedEmbedding hf).isEmbedding.secondCountableTopology

end ClassicalFPP.ABPTV.CompactRealization
