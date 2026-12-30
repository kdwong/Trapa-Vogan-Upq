import Upq.Aq.EvaluationIso
import Upq.Aq.Centralizer
import Upq.Aq.CochainEquivalence

/-! # Compact relative cohomology and the centralizer action

Use the comparison for arbitrary coefficients, before specializing to
coinduction. All cochain spaces here are explicit equivariant maps from
the exterior powers of the upper compact quotient. -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}


open CategoryTheory
namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {e : ℤ} {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 e hn hm)}
  {s : Middle e hn hm P.layout} (r : Sorting s)
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}


abbrev Γ (P : Parabolic H (frame p q m 0 e hn hm)) (j : ℕ) :=
  Representations.zuckermanDerived (P := H.pair) H.algebraic.preservesBracket P.N.ambient_bracket
    P.N.compact.coordinate.toCoalgHom.toLinearMap j

/-- The relative cohomology at one degree. Only the restriction of π
to cycles matters. Naturality is pointwise action on the values of a
cochain for operators in the centralizer of the upper Lie algebra. -/
structure Comparison (r : Sorting s) (V : Representations.{0} P.N.ambientPair) (j : ℕ)
    (Y : Representations.{0} H.pair) where
  prev : Cochains r V (j-1) →ₗ[ℂ] Cochains r V j
  next : Cochains r V j →ₗ[ℂ] Cochains r V (j+1)
  first : j = 0 → prev = 0
  complex : next.comp prev = 0
  π : Cochains r V j →ₗ[ℂ] (W H Y).V
  onto : ∀ x, ∃ v, next v = 0 ∧ π v = x
  exact : ∀ v, next v = 0 → (π v = 0 ↔ ∃ u, prev u = v)
  natural : ∀ u : UEA (p+2*m) q, Commutes u →
    ∀ v, next v = 0 → ∃ w, next w = 0 ∧
      (π w).val = rhoAction H Y u (π v).val ∧ ∀ a, w.val a = enveloping V u (v.val a)

set_option maxHeartbeats 680000 in
/-- Compact relative cohomology, equivariantly for operators in the
centralizer of the upper algebra. The coefficient module is arbitrary. -/
theorem upperCohomology (r : Sorting s)
    (V : Representations.{0} P.N.ambientPair) (j : ℕ) (i : Y ≅ (Γ P j).obj V) :
    Nonempty (Comparison r V j Y) := by
  let A := r.factor
  let L := A.resolution
  let E (k : ℕ) : A.term L V k ≃ₗ[ℂ] Cochains r V k := r.cochainIso V k
  obtain ⟨Q,ho,he,hn⟩ := A.comparison L j i
  let d := A.differential L V j
  let p₀ := A.previous L V j
  let prev := (E j).toLinearMap.comp (p₀.comp (E (j-1)).symm.toLinearMap)
  let next := (E (j+1)).toLinearMap.comp (d.comp (E j).symm.toLinearMap)
  let π : Cochains r V j →ₗ[ℂ] (W H Y).V := Q.comp (E j).symm.toLinearMap
  have hc (x) : next (E j x) = 0 ↔ d x = 0 := by simp [next]
  have hp (x) : prev (E (j-1) x) = E j (p₀ x) := by simp [prev]
  have hπ (x) : π (E j x) = Q x := congrArg Q ((E j).symm_apply_apply _)
  refine ⟨⟨prev,next,?_,?_,π,?_,?_,?_⟩⟩
  · intro hj
    have h : p₀ = 0 := by subst j; rfl
    simp [prev,h]
  · refine LinearMap.ext fun x ↦ ?_
    obtain ⟨t,rfl⟩ := (E (j-1)).surjective x
    rw [LinearMap.comp_apply,hp,LinearMap.zero_apply,hc]
    exact A.consecutive L V j t
  · intro y
    obtain ⟨v,hv,rfl⟩ := ho y
    exact ⟨E j v,(hc _).mpr hv,hπ v⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := (E j).surjective x
    rw [hπ, (E (j-1)).surjective.exists]
    simp only [hp, (E j).injective.eq_iff]
    exact he v ((hc v).mp hx)
  · intro u hu x hx
    obtain ⟨v,rfl⟩ := (E j).surjective x
    obtain ⟨hw,hq⟩ := hn u hu v ((hc _).mp hx)
    refine ⟨E j (v ≫ A.action V hu),(hc _).mpr hw,?_,r.cochain_action V j v hu⟩
    rw [hπ,hπ]
    exact congrArg Subtype.val hq

end Relative

namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 (-(q:ℤ)) hn hm)}
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}

namespace ProductCoordinates
variable (C : ProductCoordinates X Z) (r : Sorting C.s)


include C r in
theorem outside (j : ℕ) (hj : j ≠ middle p m) (i : Y ≅ (P.N.rightInductionFunctor H.algebraic.preservesBracket j).obj Z)
    (v : (W H Y).V) : v = 0 := by
  obtain ⟨B⟩ := upperCohomology r (P.N.normalizedCoinductionFunctor.obj Z) j i
  obtain ⟨f,_,rfl⟩ := B.onto v
  rw [C.vanish r hj f,map_zero]

variable (B : Comparison r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m) Y)

theorem cycle (v : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m)) :
    B.next v = 0 := C.vanish r (by omega) _

theorem quotient : Function.Bijective B.π := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨v,rfl⟩ := (B.exact x (C.cycle r B x)).mp hx
    have hpos : 0 < middle p m := Nat.add_pos_right _ (Nat.mul_pos (by omega) (by omega))
    rw [C.vanish r (by omega) v,map_zero]
  · intro x
    obtain ⟨v,_,hv⟩ := B.onto x
    exact ⟨v,hv⟩

end ProductCoordinates
end Relative
end Upq.Aq
