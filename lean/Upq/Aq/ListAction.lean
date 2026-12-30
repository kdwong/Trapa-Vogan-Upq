import ClassicalFPP.PairFormScaling
import Upq.Aq.Normalization
import Upq.Aq.FlagMultiplicity
import Upq.Aq.UpperSpectrum
import Upq.Aq.Recognize

/-! # A positive list for an arbitrary module with upper invariants -/

noncomputable section
open ClassicalFPP CategoryTheory LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq
open Angular

variable {p q : ℕ} {A : Order q} {T : Rows} {C F : Coeff q} {L : Space q}
  {r : ℤ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}

namespace Coeff.Change

theorem auxiliary (f : C.Change F 0) (L : Space q) (z : ℝ) (S : L.Bundle →ₗ[ℂ] C.V) :
    f.e.toLinearMap.comp (C.auxiliary L z S) =
      F.auxiliary L z (f.e.toLinearMap.comp S) := by
  apply L.column_ext
  intro i v
  simp only [LinearMap.comp_apply,Coeff.auxiliary_apply,map_sum,LinearEquiv.coe_coe,f.poly_zero]

theorem adjoint (f : C.Change F 0) {K : Sesqui F.V} (h : F.Adjoint K) :
    C.Adjoint (pull K f.e.toLinearMap) := by
  constructor
  · intro i j x y
    change K (f.e _) (f.e _) = K (f.e _) (f.e _)
    rw [← f.lower_zero,← f.lower_zero,h.lower]
  · intro z i j x y
    change K (f.e _) (f.e _) = K (f.e _) (f.e _)
    rw [← f.poly_zero,← f.poly_zero,h.poly]

/-- Keeping the same integral origin on both sides. -/
def adjust (f : C.Change F 0) (r : ℤ) : (C.adjust r).Change (F.adjust r) 0 :=
  ((C.adjustment r).symm.trans f).comp (F.adjustment r) (by ring)

def transport (f : C.Change F 0) (U : Correspondence A F) : Correspondence A C where
  H := pull U.H f.e.toLinearMap
  adj := f.adjoint U.adj
  simple := f.symm.simple U.simple
  represents L S x := U.represents L (f.e.toLinearMap.comp S) x
  realize L hl x hx := by
    obtain ⟨S,hs⟩ := U.realize _ hl _ hx
    exact ⟨f.e.symm.toLinearMap.comp S,by rwa [f.e.comp_symm_assoc]⟩
  weight := fun h ↦ U.weight h
  lower := by
    intro L S x hs
    let e : L.intertwiners C.D ≃ₗ[ℂ] L.intertwiners F.D :=
      BalancedTensor.intertwinerPostcomp _ _ _ f.e (fun ij ↦ f.lower_zero ij.1 ij.2)
    rw [← f.e.symm_comp_assoc S]
    exact (e.symm ⟨_,U.lower hs⟩).property
  natural := fun hl hm _ _ hs g hg ↦ U.natural hl hm _ _ hs g hg
  trace := by
    intro L hl S R x y hs hr
    rw [← U.trace hl hs hr,tracePair_apply,tracePair_apply]
    rfl
  poly := by
    intro L hl S x hs z
    rw [f.auxiliary]
    exact U.poly hl hs z

end Coeff.Change

theorem Correspondence.positive (U : Correspondence A C) (ha : A.Presents T)
    {H : Sesqui C.V} (hd : C.Adjoint H) (hs : H.IsSymm) (hp : C.Positive H) : C.Positive U.H := by
  obtain ⟨a,h₁,h₂⟩ := U.proportional ha hd hs hp
  intro x hx
  rw [h₂,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_pos h₁ (hp x hx)

open ClassicalFPP.SectionFour in
theorem Correspondence.normalized_form (U : Correspondence A ((W G X).adjust r))
    (ha : A.Presents T) (hu : X.IsUnitarizable G.context.conjugation) :
    ∃ K : G.Form X, (∀ v ≠ 0, 0 < (K.toForm v v).re) ∧
      ∀ x y, U.H x y = K.toForm x.val y.val := by
  obtain ⟨K,hk⟩ := hu
  obtain ⟨a,ha',he⟩ := U.proportional ha (adjoint_restriction G X r K)
    ⟨fun x y ↦ K.hermitian.eq x.val y.val⟩ (positive_restriction G X r K hk)
  refine ⟨pairFormRealScale K a,fun v hv ↦ ?_,fun x y ↦ by rw [he]; rfl⟩
  rw [pairFormRealScale_apply,Complex.re_ofReal_mul]
  exact mul_pos ha' (hk v hv)

theorem Correspondence.opposition (U : Correspondence A C) (hp : C.Positive U.H)
    (hl : L.Rational) : A.Nonnegative L := by
  intro x hx
  obtain ⟨S,hs⟩ := U.realize _ hl x hx
  rw [← U.trace hl hs hs]
  by_cases h : S = 0
  · simp [h]
  · exact (hp.trace (L := L) h).le

/-- In the notation of (121), the shift is −r/2. -/
def Represents (G : UnitaryPair p q) (X : Representations.{0} G.pair) (T : Rows) (r : ℤ) : Prop :=
  T.card = q ∧ ∀ A : Order q, A.Presents T →
    Nonempty (Correspondence A ((W G X).adjust r))

theorem Represents.positive (h : Represents G X T r)
    (hu : X.IsUnitarizable G.context.conjugation) : Opposition.positive T := by
  intro n A ha
  have hn := (A.card T ha).symm.trans h.1
  subst n
  obtain ⟨U⟩ := h.2 A ha
  obtain ⟨K,hk,he⟩ := U.normalized_form ha hu
  exact fun _ hl ↦ U.opposition (fun x hx ↦ by rw [he]; exact hk _ (Subtype.val_injective.ne hx)) hl

theorem Represents.nontrivial (h : Represents G X T r) : Nontrivial (W G X).V := by
  obtain ⟨A,ha⟩ := order_of_card h.1
  obtain ⟨U⟩ := h.2 A ha
  exact U.simple.1

theorem Represents.unique (hx : Represents G X T r) (hy : Represents G Y T r)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hd : Y.IsHarishChandra) (hj : Y.IsIrreducible) : Nonempty (X ≅ Y) := by
  obtain ⟨A,ha⟩ := order_of_card hx.1
  obtain ⟨U⟩ := hx.2 A ha
  obtain ⟨V⟩ := hy.2 A ha
  obtain ⟨e,_⟩ := U.compare V ha
  exact recognize hc hi hd hj hx.nontrivial
    ((((W G X).adjustment r).trans e).comp ((W G Y).adjustment r).symm (by ring))

theorem Represents.transport (hy : Represents G Y T r)
    (f : (W G X).Change (W G Y) 0) : Represents G X T r := by
  refine ⟨hy.1,fun A ha ↦ ?_⟩
  obtain ⟨U⟩ := hy.2 A ha
  exact ⟨(f.adjust r).transport U⟩

/-- Proposition 21.5, including the positive opposition form. -/
theorem positive_list (hp : p ≤ q) (hn : 0 < p+q)
    (hc : X.IsHarishChandra) (hi : X.IsIrreducible) (hs : G.IntegralCharacter X)
    (hx : X.IsUnitarizable G.context.conjugation) (hu : UpperFixed G X) :
    ∃ T L, Spectrum G X L ∧ Represents G X T (origin p q) ∧ Opposition.positive T ∧
      endpoints T = translateEntries (-(p:ℤ)) L + string 0 (q-p) := by
  obtain ⟨L,hl⟩ := spectrum_iff.mp hs
  obtain ⟨p',H,V,T,⟨e⟩,ht,he,hf⟩ := upper_list hp hn hc hi hl hu
  have hr : Represents G X T (origin p q) := by
    refine ⟨ht,fun A ha ↦ ?_⟩
    obtain ⟨F⟩ := hf A ha
    obtain ⟨U⟩ := F.correspondence ha
    exact ⟨(e.adjust _).transport U⟩
  exact ⟨T,L,hl,hr,hr.positive hx,he⟩

end Upq.Aq
