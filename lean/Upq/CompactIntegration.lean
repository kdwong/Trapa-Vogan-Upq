import Upq.CompactFrobenius
import Upq.GeneralCompact
import Upq.ConnectedForm
import Upq.CompactDecomposition
import AlgebraicFPP.RationalLieComplement

/-! # Integration of the lower differential on orthogonal summands -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
open scoped InnerProductSpace TensorProduct
namespace Upq
open Angular Upq.Compact
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {L : Space n} {δ : Angular.Weight n}


namespace Integration

lemma tangent (T : Representations.{0} G.pair) (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] G.A₀)) :
    let _ := T.coaction
    T.action (G.pair.inclusion D) = lieAction (B := ℂ ⊗[ℝ] G.A₀) T.V D :=
  T.differential D

lemma point (k : G.K) {F : Module.End ℂ T.V}
    (h : Intertwines (G.units T) (G.units T) F) (v : T.V) :
    atPoint (G.points k).ofConv T.coaction (F v) =
      F (atPoint (G.points k).ofConv T.coaction v) := by
  let _ := Aq.finiteTangent G.pair
  let _ := T.coaction
  apply atPoint_natural
  apply colinear_of_lieIntertwining_of_connected G.algebraic.separates (Aq.CompactProduct.connectedPair G)
  intro D u
  change F (lieAction (B := ℂ ⊗[ℝ] G.A₀) T.V D u) = lieAction (B := ℂ ⊗[ℝ] G.A₀) T.V D (F u)
  rw [← tangent T D]
  refine G.tangent_induction (fun z ↦ F (T.action z u) = T.action z (F u)) ?_ ?_ ?_ ?_ D
  · rw [map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · intro a b ea eb; simp only [map_add,LinearMap.add_apply,ea,eb]
  · intro c a ea; simp only [map_smul,LinearMap.smul_apply,ea]
  · exact fun i j e ↦ h ⟨(i,j),e⟩ u

lemma metric (k : G.K) (hl : L.Rational) {P : T.V →ₗ[ℂ] L.V}
    (hp : Intertwines (G.units T) (L.inflate p) P) (v w : T.V) :
    ⟪P (atPoint (G.points k).ofConv T.coaction v),
      P (atPoint (G.points k).ofConv T.coaction w)⟫_ℂ = ⟪P v,P w⟫_ℂ := by
  let _ := Aq.finiteTangent G.pair
  let B := ((innerₛₗ ℂ (E := L.V)).comp P).compl₂ P
  have hu (i j : Index p n) (e : sign i = sign j) (x y : T.V) :
      B (G.units T i j x) y = B x (G.units T j i y) := by
    change ⟪P (G.units T i j x),P y⟫_ℂ = ⟪P x,P (G.units T j i y)⟫_ℂ
    have eq (i j : Index p n) (e : sign i = sign j) (x) :
        P (G.units T i j x) = L.inflate p i j (P x) := hp ⟨(i,j),e⟩ x
    rw [eq _ _ e,eq _ _ e.symm]
    cases i <;> cases j <;> first | exact hl.hermitian _ _ _ _ | simp [Space.inflate,sign] at *
  have inv (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] G.A₀)) (x y : T.V) :
      B (T.action (G.context.conjugation.lie (G.pair.inclusion D)) x) y +
        B x (T.action (G.pair.inclusion D) y) = 0 := by
    refine G.tangent_induction (fun z ↦ B (T.action (G.context.conjugation.lie z) x) y +
      B x (T.action z y) = 0) ?_ ?_ ?_ ?_ D
    · rw [map_zero,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,add_zero]
    · intro a b ea eb
      simp only [map_add,LinearMap.add_apply]
      linear_combination ea + eb
    · intro c a ea
      simp only [map_smulₛₗ,LinearMap.smul_apply,RingHomCompTriple.comp_apply,
        RingHom.id_apply,← smul_add,ea,smul_zero]
    · intro i j e
      have hs (a : Index p n) :
          UnitaryMatrixCoordinates.rowSign p n (finSumFinEquiv a) = sign a := by
        cases a <;> simp [UnitaryMatrixCoordinates.rowSign,UnitarySection.row,sign]
      rw [G.coords.conjugate_generator,hs,hs,e,sign_sq,neg_one_smul,map_neg,
        LinearMap.neg_apply,map_neg,LinearMap.neg_apply]
      exact neg_add_eq_zero.mpr (hu j i e.symm x y)
  have hi := sesquilinear_invariant_of_connected G.context.conjugation.coordinate
    G.algebraic.separates (Aq.CompactProduct.connectedPair G) T.coaction B (by
      intro D x y
      have hd (s : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] G.A₀)) (z : T.V) :
          LinearMap.tensorComponent (tangentFunctional _ s) (T.coaction.coact z) =
            T.action (G.pair.inclusion s) z := (LinearMap.congr_fun (T.differential s) z).symm
      rw [hd,hd,← G.context.conjugation.inclusion D]; exact inv D x y) (G.points k) v w
  rw [G.real k] at hi
  exact hi

lemma retract {S : L.V →ₗ[ℂ] T.V} (hs : LowerMap L (G.units T) S) (hi : Function.Injective S) :
    ∃ P : T.V →ₗ[ℂ] L.V, Intertwines (G.units T) (L.inflate p) P ∧ ∀ v, P (S v) = v := by
  let _ := Aq.finiteTangent G.pair
  let _ := T.coaction
  have stable : Stable (G.units T) (LinearMap.range S) := by
    rintro i j e _ ⟨y,rfl⟩
    exact ⟨_,hs ⟨(i,j),e⟩ y⟩
  obtain ⟨U,hu,hU⟩ := ABPTV.lie_stable_complement G.algebraic.separates
    G.algebraic.linearReductivity (Aq.CompactProduct.connectedPair G) (LinearMap.range S)
    (by
      intro D v hv
      rw [← tangent T D]
      refine G.tangent_induction (fun z ↦ T.action z v ∈ LinearMap.range S) ?_ ?_ ?_ ?_ D
      · rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
      · intro a b ha hb; rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
      · intro c a ha; rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ha
      · exact fun i j e ↦ stable _ _ e v hv)
  have hst : Stable (G.units T) U := by
    intro i j e v hv
    obtain ⟨D,hD⟩ := G.compact_unit i j e
    rw [G.units_tangent T hD,tangent T D]
    exact hU D v hv
  obtain ⟨R,hR⟩ := S.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := R.comp (Submodule.projection _ _ hu)
  have left (x) : P (S x) = x := by
    have h := Submodule.projection_apply_left hu ⟨S x,x,rfl⟩
    exact (congrArg R h).trans (LinearMap.congr_fun hR x)
  have right (x) (hx : x ∈ U) : P x = 0 :=
    (congrArg R (Submodule.projection_apply_right hu ⟨x,hx⟩)).trans (map_zero R)
  refine ⟨P,?_,left⟩
  rintro ⟨⟨i,j⟩,e⟩ v
  obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ LinearMap.range S ⊔ U by rw [hu.sup_eq_top]; trivial)
  change P (G.units T i j (S x+y)) = L.inflate p i j (P (S x+y))
  rw [map_add,map_add,← show S (L.inflate p i j x) = _ from hs ⟨(i,j),e⟩ x,
    left,right _ (hst i j e y hy),map_add,left,right y hy,add_zero,add_zero]

lemma simple (hl : L.Simple δ) (k : G.K) :
    ∃ U : L.V ≃ₗᵢ[ℂ] L.V, ∀ S, LowerMap L (G.units T) S →
      ∀ v, atPoint (G.points k).ofConv T.coaction (S v) = S (U v) := by
  by_cases he : ∃ S : L.V →ₗ[ℂ] T.V, LowerMap L (G.units T) S ∧ S ≠ 0
  · obtain ⟨S,hs,hn⟩ := he
    have hi : Function.Injective S := by
      apply LinearMap.ker_eq_bot.mp
      by_contra h
      apply hn
      exact LinearMap.ker_eq_top.mp (hl.irreducible _ (fun i j x hx ↦ by
        rw [LinearMap.mem_ker,← hs.equiv,LinearMap.mem_ker.mp hx,map_zero]) h)
    obtain ⟨P,hp,hf⟩ := retract hs hi
    let F := P.comp ((atPoint (G.points k).ofConv T.coaction).comp S)
    have hu (x y) : ⟪F x,F y⟫_ℂ = ⟪x,y⟫_ℂ := by
      simpa only [hf] using! metric k hl.rational hp (S x) (S y)
    refine ⟨(F.isometryOfInner hu).toLinearIsometryEquiv rfl,fun R hr x ↦ ?_⟩
    have h := point k (Intertwines.comp (F := L.inflate p) hr hp) (S x)
    rw [LinearMap.comp_apply,hf] at h
    exact h
  refine ⟨LinearIsometryEquiv.refl ℂ _,fun S hs v ↦ ?_⟩
  rw [show S = 0 from by_contra fun h ↦ he ⟨S,hs,h⟩]
  rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end Integration

/-- Integrate a compact lower differential on each orthogonal simple summand.
Connectedness gives the same point action for every intertwiner. -/
theorem External.integrateLower (G : UnitaryPair p n) (T : Representations.{0} G.pair)
    (_ht : T.IsHarishChandra) (hl : L.Rational) (k : G.K) :
    ∃ U : L.V ≃ₗᵢ[ℂ] L.V, ∀ S, LowerMap L (G.units T) S →
      ∀ v, atPoint (G.points k).ofConv T.coaction (S v) = S (U v) := by
  obtain ⟨D⟩ := Space.External.complete hl
  choose U hU using fun i ↦ Integration.simple (T := T) (D.simple i) k
  let A := ∀ i, (D.L i).V
  let f : A →ₗ[ℂ] L.V :=
    { toFun := fun x ↦ ∑ i, (D.emb i).f (x i)
      map_add' := by intros; simp [A,Finset.sum_add_distrib]
      map_smul' := by intros; simp [A,Finset.smul_sum] }
  let g : A →ₗ[ℂ] L.V :=
    { toFun := fun x ↦ ∑ i, (D.emb i).f (U i (x i))
      map_add' := by intros; simp [A,Finset.sum_add_distrib]
      map_smul' := by intros; simp [A,Finset.smul_sum] }
  have hf : Function.Surjective f := fun x ↦ by
    obtain ⟨v,hv⟩ := D.complete x
    exact ⟨v,hv.symm⟩
  obtain ⟨R,hR⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hr (x) : f (R x) = x := LinearMap.congr_fun hR x
  have hi (x y : A) : ⟪g x,g y⟫_ℂ = ⟪f x,f y⟫_ℂ := by
    simp only [g,f,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases e : i = j
    · subst j; rw [(D.emb i).isometry,(D.emb i).isometry,LinearIsometryEquiv.inner_map_map]
    rw [D.orth j i (Ne.symm e),D.orth j i (Ne.symm e)]
  refine ⟨((g.comp R).isometryOfInner (fun x y ↦ by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hi,hr,hr])).toLinearIsometryEquiv rfl,?_⟩
  intro S hs v
  suffices ∀ x : A, atPoint (G.points k).ofConv T.coaction (S (f x)) = S (g x) by
    simpa only [hr] using! this (R v)
  intro x
  simp only [f,g,LinearMap.coe_mk,AddHom.coe_mk,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ hU i (S.comp (D.emb i).f) ?_ (x i)
  apply LowerMap.mk
  · exact fun a b v ↦ hs.fixed a b _
  · intro a b v
    simp only [LinearMap.comp_apply,hs.equiv,(D.emb i).equiv]

end Upq
