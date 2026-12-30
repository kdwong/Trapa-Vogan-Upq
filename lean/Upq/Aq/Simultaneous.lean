import Upq.Aq.CompactPair

/-! # A common family of compact matrix coefficients -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq.Correspondence
open Angular

variable {q : ℕ} {A : Order q} {T : Rows} {C F : Coeff q} {L M : Space q}
  (U : Correspondence A C) (V : Correspondence A F)

/-- The two maps are applied at the same vector of the test module. -/
def paired : Set (C.V × F.V) :=
  {w | ∃ (L : Space q) (_ : L.Rational) (x : L.V) (S : L.V →ₗ[ℂ] C.V)
    (S' : L.V →ₗ[ℂ] F.V), U.represents L S x ∧ V.represents L S' x ∧
    ∃ u, (S u,S' u) = w}

def relation : Submodule ℂ (C.V × F.V) := Submodule.span ℂ (U.paired V)

theorem same_pair {w w' : C.V × F.V} (hw : w ∈ U.paired V) (hw' : w' ∈ U.paired V) :
    U.H w.1 w'.1 = V.H w.2 w'.2 := by
  obtain ⟨M,hm,y,R,R',hr,hr',u,rfl⟩ := hw
  obtain ⟨L,hl,x,S,S',hs,hs',v,rfl⟩ := hw'
  refine trace_ext U.adj V.adj hl (U.lower hs) (U.lower hr) (V.lower hs') (V.lower hr') ?_ u v
  intro f hf
  rw [U.trace hm hr (U.natural hl hm _ _ hs f hf),
    V.trace hm hr' (V.natural hl hm _ _ hs' f hf)]

theorem same {w w' : C.V × F.V} (hw : w ∈ U.relation V) (hw' : w' ∈ U.relation V) :
    U.H w.1 w'.1 = V.H w.2 w'.2 := by
  refine LinearMap.eqOn_span (f := (U.H w.1).comp (fst ℂ C.V F.V))
    (g := (V.H w.2).comp (snd ℂ C.V F.V)) ?_ hw'
  intro y hy
  exact LinearMap.eqOn_span (f := (U.H.flip y.1).comp (fst ℂ C.V F.V))
    (g := (V.H.flip y.2).comp (snd ℂ C.V F.V)) (fun _ hx ↦ U.same_pair V hx hy) hw

theorem transpose {w : C.V × F.V} (hw : w ∈ U.relation V) : w.swap ∈ V.relation U := by
  refine map_mem_of_span (LinearEquiv.prodComm ℂ C.V F.V).toLinearMap hw ?_
  rintro _ ⟨L,hl,x,S,S',hs,hs',u,rfl⟩
  exact Submodule.subset_span ⟨L,hl,x,S',S,hs',hs,u,rfl⟩

theorem stableD (i j : Fin q) {w : C.V × F.V} (hw : w ∈ U.relation V) :
    (C.D i j w.1, F.D i j w.2) ∈ U.relation V := by
  refine map_mem_of_span ((C.D i j).prodMap (F.D i j)) hw ?_
  rintro _ ⟨L,hl,x,S,S',hs,hs',u,rfl⟩
  exact Submodule.subset_span ⟨L,hl,x,S,S',hs,hs',L.E i j u,
    Prod.ext (U.lower hs (i,j) u) (V.lower hs' (i,j) u)⟩

def contraction (L : Space q) : L.contragredient.Bundle →ₗ[ℂ] L.V :=
  Space.contract (U := L) (L := L.contragredient)
    ⟨LinearMap.id,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩

theorem contraction_equiv (L : Space q) : contraction L ∈ L.contragredient.defining.intertwiners L.E :=
  fun ij x ↦ (Space.contract_equiv _ ij.1 ij.2 x).symm

theorem entry (L : Space q) (z : ℝ) (i j : Fin q) (S : L.V →ₗ[ℂ] C.V) (u : L.V) :
    C.auxiliary L.contragredient z (S.comp (contraction L))
      (L.contragredient.insertAt i (L.insertAt j u)) = C.P z i j (S u) := by
  let e : L.contragredient.Embedding L.contragredient :=
    ⟨LinearMap.id,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩
  have h (k) : contraction L (L.contragredient.insertAt k (L.insertAt j u)) =
      L.component k (L.insertAt j u) := Space.contract_insert e k _
  rw [Coeff.auxiliary_apply,sum_eq_single j]
  · rw [comp_apply,h,Space.insert_apply,if_pos rfl]
  · intro k _ hk
    rw [comp_apply,h,Space.insert_apply,if_neg (Ne.symm hk),map_zero,map_zero]
  · simp

theorem stableP (z : ℝ) (i j : Fin q) {w : C.V × F.V} (hw : w ∈ U.relation V) :
    (C.P z i j w.1, F.P z i j w.2) ∈ U.relation V := by
  refine map_mem_of_span ((C.P z i j).prodMap (F.P z i j)) hw ?_
  rintro _ ⟨L,hl,x,S,S',hs,hs',u,rfl⟩
  have hm := hl.contragredient
  have ha := U.natural hl hm.defining S x hs _ (contraction_equiv L)
  have hb := V.natural hl hm.defining S' x hs' _ (contraction_equiv L)
  exact Submodule.subset_span ⟨_,hm.defining,_,_,_,U.poly hm ha z,V.poly hm hb z,
    L.contragredient.insertAt i (L.insertAt j u),
    Prod.ext (entry L z i j S u) (entry L z i j S' u)⟩

theorem lowest (ha : A.Presents T) :
    ∃ (L : Space q) (_ : L.Simple A.γ) (x : L.V) (S : L.V →ₗ[ℂ] C.V),
      U.represents L S x ∧ 0 < (tracePair L U.H S S).re ∧ (tracePair L U.H S S).im = 0 := by
  obtain ⟨L,hl⟩ := Space.External.simple ha.2.1
  obtain ⟨x,hx,h₀,hk⟩ := hl.highest
  obtain ⟨S,hs⟩ := U.realize _ hl.rational x hx
  refine ⟨L,hl,x,S,hs,?_⟩
  rw [U.trace hl.rational hs hs,Order.H,Order.operator_eq,
    Space.highest_product hl.rational ha.2.1 hx hk _ (fun c h ↦ (A.regular ha c h).1),
    inner_self_eq_norm_sq_to_K]
  change 0 < ((‖x‖ : ℂ)^2).re ∧ ((‖x‖ : ℂ)^2).im = 0
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h₀),rfl⟩

end Upq.Aq.Correspondence
