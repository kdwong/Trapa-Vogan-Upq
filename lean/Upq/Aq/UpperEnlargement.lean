import Upq.Aq.Cochains
import Upq.Aq.Changes

/-! # The polynomial identity under upper enlargement, Lemma 21.3 -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}


namespace Relative
open Rows Wedge ClassicalFPP.LieCochain
variable {hn : 0 < p+q} {hm : 0 < m+0}
  {H : UnitaryPair (p+2*m) q}
  {P : Parabolic H (frame p q m 0 (-(q:ℤ)) hn hm)}
  {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair}
  {Y : Representations.{0} H.pair}

namespace ProductCoordinates
variable (C : ProductCoordinates X Z) (r : Sorting C.s)

open CategoryTheory

variable (B : Comparison r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m) Y)

def descent : (W H Y).V ≃ₗ[ℂ] (W G X).V :=
  (LinearEquiv.ofBijective B.π (C.quotient r B)).symm.trans
    (LinearEquiv.ofBijective (C.cochainMap r) (C.bijective r))

theorem on_cycle (v : Cochains r (P.N.normalizedCoinductionFunctor.obj Z) (middle p m)) :
    C.descent r B (B.π v) = C.cochainMap r v := by
  let a := LinearEquiv.ofBijective B.π (C.quotient r B)
  change C.cochainMap r (a.symm (a v)) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 600000 in
/-- The evaluation of relative cochains intertwines the action of every
element of the enveloping algebra commuting with the upper factor, whenever
the evaluation on coefficients intertwines this action. -/
private theorem descent_action (u : UEA (p+2*m) q) (hu : Commutes u)
    (A : Module.End ℂ (W H Y).V) (D : Module.End ℂ X.V)
    (ha : ∀ x : (W H Y).V, rhoAction H Y u x.val = (A x).val)
    (hd : ∀ v, C.evaluated r (enveloping (P.N.normalizedCoinductionFunctor.obj Z) u v) = D (C.evaluated r v))
    (x : (W H Y).V) :
    D (C.descent r B x).val = (C.descent r B (A x)).val := by
  obtain ⟨v,rfl⟩ := (C.quotient r B).2 x
  obtain ⟨w,_,hw,he⟩ := B.natural u hu v (C.cycle r B v)
  have h : B.π w = A (B.π v) := Subtype.ext (hw.trans (ha _))
  rw [← h,C.on_cycle,C.on_cycle]
  exact (hd (v.val (volume p m))).symm.trans (congrArg (C.evaluated r) (he (volume p m)).symm)

theorem lower (i j : Fin q) (x : (W H Y).V) :
    (W G X).D i j (C.descent r B x) = C.descent r B ((W H Y).D i j x) := by
  refine Subtype.ext (C.descent_action r B _ (commutes_D _ i j) ((W H Y).D i j)
    (Axes.D (G.units X) i j) ?_ ((C.evaluation r).lower i j) x)
  intro y
  rw [map_entryD,units_eq]
  rfl

theorem poly (z : ℝ) (i j : Fin q) (x : (W H Y).V) :
    (W G X).P z i j (C.descent r B x) = C.descent r B ((W H Y).P z i j x) := by
  refine Subtype.ext (C.descent_action r B _ (commutes_P _ z i j) ((W H Y).P z i j)
    (Aux.P (G.units X) z i j) ?_ ?_ x)
  · intro y
    rw [map_entryP,units_eq]
    rfl
  intro v
  rw [map_entryP]
  exact (C.evaluation r).polynomial z i j _

end ProductCoordinates
end Relative

variable {H : UnitaryPair (p+2*m) q} {X : Representations.{0} G.pair} {Y : Representations.{0} H.pair}

def UpperExtension (G : UnitaryPair p q) (H : UnitaryPair (p+2*m) q)
    (X : Representations.{0} G.pair) (Y : Representations.{0} H.pair) : Prop :=
  ∃ (hn : 0 < p+q) (hm : 0 < m+0), ExtendsBy (-(q:ℤ)) hn hm G H X Y

/-- In every other degree the space of upper invariants vanishes. -/
theorem upper_outside {hn : 0 < p+q} {hm : 0 < m+0}
    {P : Parabolic H (frame p q m 0 (-(q:ℤ)) hn hm)} {Z : Representations.{0} P.pair}
    (h : Product (-(q:ℤ)) hn hm G H P X Z) (j : ℕ) (hj : j ≠ P.N.degree)
    (v : (W H ((P.N.rightInductionFunctor H.algebraic.preservesBracket j).obj Z)).V) : v = 0 := by
  obtain ⟨C⟩ := Relative.product_coordinates h
  obtain ⟨r⟩ := Relative.Sorting.exists C.s
  rw [P.degree_eq,Relative.upper_degree] at hj
  exact C.outside r j hj (CategoryTheory.Iso.refl _) v

/-- No range or irreducibility hypothesis enters the compact calculation. -/
theorem UpperExtension.coefficients (he : UpperExtension G H X Y) :
    Nonempty ((W H Y).Change (W G X) 0) := by
  obtain ⟨hn,hm,P,Z,h,⟨i⟩⟩ := he
  obtain ⟨C⟩ := Relative.product_coordinates h
  obtain ⟨r⟩ := Relative.Sorting.exists C.s
  rw [P.degree_eq,Relative.upper_degree] at i
  obtain ⟨B⟩ := Relative.upperCohomology r (P.N.normalizedCoinductionFunctor.obj Z) (Relative.middle p m) i
  exact ⟨C.descent r B,by simpa using C.lower r B,by simpa using C.poly r B⟩

end Upq.Aq
