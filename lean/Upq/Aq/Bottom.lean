import Upq.Aq.RestrictedInjectives

/-! # Identification of the left edge with the ordinary Zuckerman complex -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Representations CategoryTheory Invariant
local notation "𝔨" => Rows.compactLie G
namespace UpperFactor
variable {P : Parabolic G J} (A : UpperFactor P)
  {V U : Representations.{0} P.N.ambientPair} {Y : Representations.{0} G.pair} {u : UEA p q}
local notation "Γ" => zuckermanFunctor (P := G.pair) (Q := P.N.ambientPair)
  G.algebraic.preservesBracket
  P.N.compact.coordinate.toCoalgHom.toLinearMap
local notation "R" => P.N.stage.restrictAmbientToCompact
variable (D : CategoryTheory.InjectiveResolution V)
variable (L : A.S.Source)
local notation "Δ" => L.grid (columns D)
local notation "K" => complex D

def vertical (j) : G.upperInvariants ((K).X j) ≃ₗ[ℂ] (Δ).V 0 (j+1) :=
  A.edge (D.cocomplex.X j)

theorem vertical_d (j) (v : G.upperInvariants ((K).X j)) :
    A.vertical D L (j+1) (push ((K).d j (j+1)) v) =
      (Δ).u (A.vertical D L j v) := A.edge_map _ _

theorem vertical_closed (j) (v : G.upperInvariants ((K).X j)) :
    (Δ).u (A.vertical D L j v) = 0 ↔ push ((K).d j (j+1)) v = 0 := by
  rw [← A.vertical_d]
  exact (A.vertical D L (j+1)).map_eq_zero_iff

set_option maxHeartbeats 500000 in
theorem vertical_image (j) (v : G.upperInvariants ((K).X j)) :
    (∃ t, (Δ).u t = A.vertical D L j v) ↔ (∃ t, push ((K).d (j-1) j) t = v) := by
  cases j with
  | zero =>
    have hz : (K).d 0 0 = 0 := (K).shape _ _ (by simp)
    have hu : (Δ).u (i := 0) (j := 0) = 0 := rfl
    have hp : push ((K).d 0 0) = 0 := by rw [hz]; rfl
    change (∃ t, (Δ).u t = A.vertical D L 0 v) ↔ (∃ t, push ((K).d 0 0) t = v)
    simp only [hu,hp,LinearMap.zero_apply,exists_const]
    exact eq_comm.trans ((A.vertical D L 0).map_eq_zero_iff.trans eq_comm)
  | succ j =>
    rw [(A.vertical D L j).surjective.exists]
    apply exists_congr
    intro x
    exact (congrArg (· = A.vertical D L (j+1) v) (A.vertical_d D L j x).symm).to_iff.trans
      (A.vertical D L (j+1)).injective.eq_iff

def operator (hu : Commutes u) : Grid.Operator (Δ) :=
  L.pointwise (columns D)
    (fun
      | 0 => A.action V hu
      | i+1 => A.action (D.cocomplex.X i) hu)
    (by
      rintro (_|j)
      · rw [SplitPair.Target.d,columns_zero]
        exact A.action_natural (D.ι.f 0) hu
      · exact A.action_natural (D.cocomplex.d j (j+1)) hu)

theorem vertical_op (hu : Commutes u) (j) (v : G.upperInvariants ((K).X j)) :
    A.vertical D L j (op _ hu v) = (A.operator D L hu).f (A.vertical D L j v) :=
  A.edge_action hu v

/-! ## The cohomology quotient on the left edge -/

set_option maxHeartbeats 600000 in
theorem result (n : ℕ) (e : Y ≅ (K).homology n) :
    ∃ T : Grid.Result (Δ) n (G.upperInvariants Y),
      ∀ (u : UEA p q) (hu : Commutes u) (v : (Δ).V 0 (n+1)), (Δ).u v = 0 →
        T.q ((A.operator D L hu).f v) = op Y hu (T.q v) := by
  obtain ⟨Q,hq,he,hn⟩ := Invariant.cochains (K) n e
  let q₀ := Q.comp (A.vertical D L n).symm.toLinearMap
  have h (v) : q₀ (A.vertical D L n v) = Q v :=
    congrArg Q ((A.vertical D L n).symm_apply_apply v)
  have ho (w) : ∃ v, (Δ).u v = 0 ∧ q₀ v = w := by
    obtain ⟨v,hv,rfl⟩ := hq w
    exact ⟨_,(A.vertical_closed D L n v).mpr hv,h v⟩
  have hx (v : (Δ).V 0 (n+1)) (hv : (Δ).u v = 0) : q₀ v = 0 ↔ ∃ t, (Δ).u t = v := by
    obtain ⟨x,rfl⟩ := (A.vertical D L n).surjective v
    rw [h,he x ((A.vertical_closed D L n x).mp hv),A.vertical_image]
  refine ⟨⟨q₀,ho,hx⟩,?_⟩
  intro u hu v hv
  obtain ⟨x,rfl⟩ := (A.vertical D L n).surjective v
  change q₀ ((A.operator D L hu).f (A.vertical D L n x)) = op Y hu (q₀ _)
  rw [← A.vertical_op,h,h,hn u hu x ((A.vertical_closed D L n x).mp hv)]

/-! ## The bottom cohomology of the double complex -/

abbrev term (V : Representations.{0} P.N.ambientPair) (j : ℕ) :=
  L.X (j+1) ⟶ A.S.top ((R).obj V)

def differential (V : Representations.{0} P.N.ambientPair) (j : ℕ) :
    A.term L V j →ₗ[ℂ] A.term L V (j+1) :=
  Linear.leftComp ℂ _ (L.d (j+1))

def previous (V : Representations.{0} P.N.ambientPair) :
    ∀ j, A.term L V (j-1) →ₗ[ℂ] A.term L V j
  | 0 => 0
  | j+1 => A.differential L V j

theorem consecutive (V : Representations.{0} P.N.ambientPair) (j) (x : A.term L V (j-1)) :
    A.differential L V j (A.previous L V j x) = 0 := by
  cases j with
  | zero => exact map_zero (A.differential L V 0)
  | succ j =>
    change L.d (j+2) ≫ L.d (j+1) ≫ x = 0
    rw [← Category.assoc,L.sq,Limits.zero_comp]

include D in
theorem bottom_image (j) (v : A.term L V j) :
    (∃ t, (Δ).r t = (show (Δ).V (j+1) 0 from v)) ↔ (∃ t, A.previous L V j t = v) := by
  cases j with
  | zero =>
    change (∃ _ : (Δ).V 0 0, (0 : A.term L V 0) = v) ↔
      (∃ _ : A.term L V 0, (0 : A.term L V 0) = v)
    simp
  | succ j => exact Iff.rfl

set_option maxHeartbeats 430000 in
theorem comparison (j) (e : Y ≅ (zuckermanDerived (P := G.pair) G.algebraic.preservesBracket P.N.ambient_bracket
    P.N.compact.coordinate.toLinearMap j).obj V) :
    ∃ Q : A.term L V j →ₗ[ℂ] G.upperInvariants Y,
      (∀ w, ∃ y, A.differential L V j y = 0 ∧ Q y = w) ∧
      (∀ y, A.differential L V j y = 0 → (Q y = 0 ↔ ∃ t, A.previous L V j t = y)) ∧
      ∀ (u : UEA p q) (hu : Commutes u) y, A.differential L V j y = 0 →
        A.differential L V j (y ≫ A.action V hu) = 0 ∧ Q (y ≫ A.action V hu) = op Y hu (Q y) := by
  let := enoughInjectives P.N.ambient_bracket
  let D := CategoryTheory.InjectiveResolution.of V
  let i : Y ≅ (complex D).homology j := e ≪≫ D.isoRightDerivedObj (Γ) j
  obtain ⟨T,ht⟩ := A.result D L j i
  refine ⟨T.π,T.surj,?_,?_⟩
  · intro y hy
    exact (T.kernel (x := y) hy).trans (A.bottom_image D L j y)
  · intro u hu y hy
    let O := A.operator D L hu
    have hr : (L.grid (columns D)).r (O.f (i := j+1) (j := 0) y) = 0 :=
      (O.r _).symm.trans ((congrArg (O.f (i := j+2) (j := 0)) hy).trans (map_zero _))
    exact ⟨hr,O.natural T (op Y hu) (ht u hu) y hy⟩

end UpperFactor
end Upq.Aq

end
