import AlgebraicFPP.WeaklyGood

/-! Induction in stages and the good-range criterion, on the algebraic
Harish-Chandra categories. The two external inputs are kept separate. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra LieModule
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule
variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀}
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (X : HC.{0} (ambient P ha)) [CommRing B] [HopfAlgebra ℂ B]
  (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀


/-- The part of the good-range theorem concerning irreducibility. -/
def GoodRangeSimple : Prop :=
  ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B] (Q : ProperThetaStableParabolic P B)
    (hb : IsLinearlyReductive.{0} B) (Z : HC.{0} (levi Q hb)) (ξ : Module.Dual ℂ Q.C.h),
    letI := restrictedPresentation Q hb
    Simple Z → Q.HasLeviInfinitesimalCharacter Z.obj ξ →
    (∀ β, 0 < Q.shiftedPairing ξ β) →
    IsZero ((rightInduction Q ha hb Q.degree).obj Z.obj) ∨
      Simple ((rightInduction Q ha hb Q.degree).obj Z.obj)

/-- The actual simple inducing object together with a subquotient of
middle-degree induction. The shifted parameter need not be regular. -/
structure SubquotientAt where
  Z : HC.{0} (levi Q hb)
  parameter : Module.Dual ℂ Q.C.h
  simple : Simple Z
  character : letI := restrictedPresentation Q hb
              Q.HasLeviInfinitesimalCharacter Z.obj parameter
  selected : X.obj.IsSubquotient ((rightInduction Q ha hb Q.degree).obj Z.obj)

omit [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] in
theorem simple_subquotient_nonzero {K l : Type*} [Group K] [LieRing l] [LieAlgebra ℂ l]
    {R : HarishChandraPair K l} {U V : GK.{0} R} [Simple U] (h : U.IsSubquotient V) :
    ¬ IsZero V := by
  intro hV
  obtain ⟨S,i,q,hi,hq⟩ := h
  have hz : 𝟙 S = 0 := (cancel_mono i).mp (hV.eq_of_tgt _ _)
  have hq0 : q = 0 := by
    simpa only [Category.id_comp,zero_comp] using congrArg (fun f : S ⟶ S ↦ f ≫ q) hz
  exact id_nonzero U ((cancel_epi q).mp (by rw [Category.comp_id, comp_zero, hq0]))

theorem SubquotientAt.realization (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (S : SubquotientAt ha X Q hb) (h : ∀ β, 0 < Q.shiftedPairing S.parameter β) :
    HasProperWeaklyGood ha X := by
  have h₁ := (HC.simple_iff X).mp hX
  have h₂ := (hi Q hb S.Z S.parameter S.simple S.character h).resolve_left
    (simple_subquotient_nonzero S.selected)
  exact ⟨B,inferInstance,inferInstance,Q,hb,S.Z,S.parameter,S.simple,
    S.character,fun β ↦ (h β).le,S.selected.nonempty_iso⟩

/-- The subquotient statement for the outer induction. The grading
of the first induction is allowed to be central. -/
def OuterStages (C : PositiveCartan 𝔤) (H₀ : C.h) (Λ₀ : Module.Dual ℂ C.h) : Prop :=
  ∀ H : C.h,
    (∃ T : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (T : g₀)) →
    (∀ α : C.h.root, (α.1 H).im = 0) →
    (∀ α : C.h.root, 0 ≤ (α.1 H₀).re → 0 ≤ (α.1 H).re) →
    nonnegativeRootSubalgebra C.h H ≠ ⊤ →
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B)
      (S : SubquotientAt ha X Q hb) (e : Q.C = C), (e ▸ Q.grading : C.h) = H ∧
      (e ▸ (S.parameter + Q.rhoU) : Module.Dual ℂ C.h) = Λ₀

theorem realization_of_outer (C : PositiveCartan 𝔤) (H₀ : C.h) (Λ₀ : Module.Dual ℂ C.h)
    (hX : Simple X) (hi : GoodRangeSimple (P := P) ha) (hs : OuterStages ha X C H₀ Λ₀)
    (H : C.h) (hr : ∃ T : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (T : g₀))
    (hα : ∀ α : C.h.root, (α.1 H).im = 0)
    (hle : ∀ α : C.h.root, 0 ≤ (α.1 H₀).re → 0 ≤ (α.1 H).re)
    (hne : nonnegativeRootSubalgebra C.h H ≠ ⊤)
    (hpos : ∀ α : C.h.root, 0 < (α.1 H).re → 0 < (C.rootSystem.coroot' α Λ₀).re) :
    HasProperWeaklyGood ha X := by
  obtain ⟨B,_,_,Q,hb,S,e,he,hf⟩ := hs H hr hα hle hne
  apply SubquotientAt.realization ha X Q hb hX hi S
  subst C
  rw [← hf,← he] at hpos
  exact fun β ↦ hpos β.val β.property

/-- In the absence of a proper weakly good realization, each proper
coarsening has a nilradical root with nonpositive shifted coroot pairing. -/
theorem OuterStages.nonpositive_coroot
    {C : PositiveCartan (ℂ ⊗[ℝ] g₀)} {H₀ : C.h} {Λ₀ : Module.Dual ℂ C.h}
    (hs : OuterStages ha X C H₀ Λ₀)
    (hX : Simple X) (hi : GoodRangeSimple (P := P) ha)
    (hno : ¬ HasProperWeaklyGood ha X)
    (H : C.h) (hr : ∃ T : P.kReal, (H : ℂ ⊗[ℝ] g₀) = Complex.I ⊗ₜ[ℝ] (T : g₀))
    (hα : ∀ α : C.h.root, (α.1 H).im = 0)
    (hle : ∀ α : C.h.root, 0 ≤ (α.1 H₀).re → 0 ≤ (α.1 H).re)
    (hne : nonnegativeRootSubalgebra C.h H ≠ ⊤) :
    ∃ α : C.h.root, 0 < (α.1 H).re ∧ (C.rootSystem.coroot' α Λ₀).re ≤ 0 := by
  by_contra hx
  apply hno
  apply realization_of_outer ha X C H₀ Λ₀ hX hi hs H hr hα hle hne
  exact fun α h ↦ lt_of_not_ge fun hn ↦ hx ⟨α,h,hn⟩

end ClassicalFPP.ABPTV
