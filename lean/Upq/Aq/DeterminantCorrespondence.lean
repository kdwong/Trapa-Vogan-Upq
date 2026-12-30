import Upq.Aq.DeterminantPush

/-! # The multiplicity relation on the determinant space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}
variable {U : Realization A C E t} {F : Coeff q}
  {S T : (L.source p).V →ₗ[ℂ] C.V} {x y : (L.source p).V}
  {P Q : L.V →ₗ[ℂ] F.V}
namespace DetSpace
variable {W : DetSpace U F}
open Order
variable {B : Order q} {J : A.Shift B t p} {D R : Rows} {c : ℝ} {v w : L.V}

structure Lift (J : A.Shift B t p) (c : ℝ) (L : Space q) (x : (L.source p).V) (v : L.V) : Prop where
  weight : v ∈ L.weight B.γ
  exists_link : ∃ v', J.Linked L x v' ∧ B.H L v' = B.H L v
  pair : ∀ y w, J.Linked L y w →
    ⟪Shift.form A L t p y,x⟫_ℂ = (c:ℂ) * ⟪B.H L w,v⟫_ℂ

theorem Lift.signed (h : Lift J c L x v) : L.minus.Signed (d := p) (-1) x := by
  obtain ⟨_,hh,_⟩ := h.exists_link
  exact hh.signed

theorem Lift.source (h : Lift J c L x v) : x ∈ (L.source p).weight A.γ := by
  obtain ⟨_,hh,_⟩ := h.exists_link
  exact hh.source.weight

theorem Lift.inner (h : Lift J c L x v) (g : Lift J c L y w) :
    ⟪Shift.form A L t p y,x⟫_ℂ = (c:ℂ) * ⟪B.H L w,v⟫_ℂ := by
  obtain ⟨w',hh,he⟩ := g.exists_link
  rw [h.pair y _ hh,he]

def models (W : DetSpace U F) (J : A.Shift B t p) (c : ℝ)
    (L : Space q) (P : L.V →ₗ[ℂ] F.V) (v : L.V) :=
  L.Rational ∧ ∃ x S, Lift J c L x v ∧ U.represents (L.source p) S x ∧ W.Covers L S P

def Normalized (J : A.Shift B t p) (c : ℝ) :=
  0 < c ∧ ∀ M : Space q, B.generated M ≤ J.comparison M c

theorem realize (W : DetSpace U F) (hb : B.Presents R) (hc : Normalized J c)
    (hl : L.Rational) (hv : v ∈ L.weight B.γ) : ∃ P, W.models J c L P v := by
  obtain ⟨w,hw,he⟩ := generated_image hb hl hv
  obtain ⟨x,hx,hg⟩ := hc.2 _ hw
  obtain ⟨S,hs⟩ := U.realize _ ((hl.twist (-1)).power p) _ hx.source.weight
  obtain ⟨P,hP⟩ := W.cover hl hs hx.signed
  refine ⟨P,hl,x,S,⟨hv,⟨w,hx,he⟩,?_⟩,hs,hP⟩
  intro y u hu
  rw [hg y u hu,hermitian hb hl hu.target.weight hw.weight,he,← hermitian hb hl hu.target.weight hv]

theorem Lift.map (h : Lift J c L x v) (hl : L.Rational) (hm : M.Rational)
    (f : L.V →ₗ[ℂ] M.V) (hf : f ∈ L.intertwiners M.E) :
    Lift J c M (powerMap (L := L.minus) (M := M.minus) f p x) (f v) := by
  have hf (i j u) := (hf (i,j) u).symm
  obtain ⟨w,hw,he⟩ := h.exists_link
  refine ⟨map_weight _ hf h.weight,⟨_,hw.map hl hm f hf,?_⟩,?_⟩
  · rw [opposition_map hl hm _ hf,opposition_map hl hm _ hf,he]
  intro y u hy
  have hd := hl.adjoint_equiv hm (f := f) hf
  have hg := minus_equiv (adjoint f) hd
  rw [power_adjoint,Shift.form_apply,← opposition_map ((hm.twist (-1)).power _) ((hl.twist (-1)).power _)
    _ (power_equiv (L := M.minus) (M := L.minus) (adjoint f) hg p),
    ← power_fused (L := M.minus) (M := L.minus) (adjoint f) hg,← Shift.form_apply,
    h.pair _ _ (hy.map hm hl _ hd),opposition_map hm hl _ hd,adjoint_inner_left]

theorem models.natural (h : W.models J c L P v) (hm : M.Rational)
    (f : M.V →ₗ[ℂ] L.V) (hf : f ∈ M.intertwiners L.E) :
    W.models J c M (P.comp f) (adjoint f v) := by
  obtain ⟨hl,x,S,hx,hs,hP⟩ := h
  have hd := adjoint_compact hl hm hf
  refine ⟨hm,_,_,hx.map hl hm _ hd,?_,hP.natural f⟩
  have he := minus_equiv (adjoint f) (fun i j u ↦ (hd (i,j) u).symm)
  exact U.toCorrespondence.push ((hl.twist (-1)).power p) ((hm.twist (-1)).power p)
    hs _ (fun ij u ↦ (power_equiv (L := L.minus) (M := M.minus) (adjoint f) he p ij.1 ij.2 u).symm)

section
/-! ## Trace and the action at ordinary spectral parameters -/

theorem models.weight (h : W.models J c L P v) : v ∈ L.weight B.γ := by
  obtain ⟨_,_,_,hh,_⟩ := h
  exact hh.weight

theorem models.lower (h : W.models J c L P v) : P ∈ L.intertwiners F.D := by
  obtain ⟨_,_,_,_,hs,hP⟩ := h
  exact hP.equivariant hs

def form (W : DetSpace U F) (c : ℝ) := (((Minor.number p / c : ℝ):ℂ)) • W.H

theorem form_adj (W : DetSpace U F) (c : ℝ) : F.Adjoint (W.form c) := by
  constructor
  · intro i j x y
    rw [form,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      W.adj.lower]
  · intro z i j x y
    rw [form,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,
      W.adj.poly]

theorem form_positive (W : DetSpace U F) (hc : 0 < c) : F.Positive (W.form c) := by
  intro a ha
  rw [form,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  exact mul_pos (div_pos (Minor.number_pos _) hc) (W.pos _ ha)

theorem models.trace (hc : 0 < c) (h : W.models J c L P v) (g : W.models J c L Q w) :
    tracePair L (W.form c) P Q = ⟪B.H L w,v⟫_ℂ := by
  obtain ⟨hl,x,S,hx,hs,hP⟩ := h
  obtain ⟨_,y,T,hy,ht,hQ⟩ := g
  have he := hP.trace hQ hl hs ht hx.signed hy.signed
  rw [hx.inner hy] at he
  have hh : tracePair L (W.form c) P Q = (Minor.number p / c:ℂ) * tracePair L W.H P Q := by
    simp only [form,tracePair_apply,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_div,← mul_sum]
  rw [hh,div_mul_eq_mul_div,he,mul_div_cancel_left₀ _ (by exact_mod_cast hc.ne')]

theorem nontrivial (W : DetSpace U F) (hb : B.Presents R) (hc : Normalized J c) :
    Nontrivial F.V := by
  obtain ⟨L,hl⟩ := Space.External.simple hb.2.1
  obtain ⟨v,hv,hne,hk⟩ := hl.highest
  obtain ⟨P,hP⟩ := W.realize hb hc hl.rational hv
  have he := hP.trace hc.1 hP
  rw [fixes_highest hb hl.rational hv hk] at he
  by_contra! h
  have : Subsingleton F.V := h
  rw [show P = 0 from Subsingleton.elim _ _,show tracePair L (W.form c) 0 0 = 0 by simp] at he
  exact (inner_self_ne_zero.mpr hne) he.symm

variable (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D t)

include ha hb hp ht

theorem Lift.next {x : (L.defining.source p).V} {v : L.Bundle}
    (h : Lift J c L.defining x v) (hl : L.Rational) (z : ℝ) :
    Lift J c L.defining (A.advance L t p z x) (((z:ℂ)+p) • B.P L (t+z) v) := by
  obtain ⟨u,hu,he⟩ := h.exists_link
  refine ⟨Submodule.smul_mem _ _ (B.P_weight hl _ h.weight),
    ⟨_,hu.advance ha hb hp ht hl z,?_⟩,?_⟩
  · have hq := polynomial_radical hb hl (Submodule.sub_mem _ hu.target.weight h.weight)
      (by rw [map_sub,he,sub_self]) (t+z)
    rw [map_sub,map_sub,sub_eq_zero] at hq
    rw [map_smul,map_smul,hq]
  intro y w g
  rw [← advance_hermitian ha hp ht hl g.source g.signed hu.source hu.signed,
    h.pair _ _ (g.advance ha hb hp ht hl z),map_smul,inner_smul_left,inner_smul_right,
    map_add,Complex.conj_ofReal,map_natCast,polynomial_adjoint hb hl g.target.weight h.weight]

theorem models.scaled {v : L.Bundle} {P : L.Bundle →ₗ[ℂ] F.V}
    (h : W.models J c L.defining P v) (hl : L.Rational) (z : ℝ) :
    W.models J c L.defining (((z:ℂ)+p) • F.auxiliary L (t+z) P) (((z:ℂ)+p) • B.P L (t+z) v) := by
  obtain ⟨_,x,S,hx,hs,hP⟩ := h
  exact ⟨hl.defining,_,_,hx.next ha hb hp ht hl z,next_rep hl hs z,hP.next hl hs hx.signed z⟩
end

section
/-! ## Linearity of the multiplicity relation -/

theorem models.add (hb : B.Presents R) (hc : Normalized J c)
    (h : W.models J c L P v) (g : W.models J c L Q w) : W.models J c L (P+Q) (v+w) := by
  obtain ⟨T,hT⟩ := W.realize hb hc h.1 (Submodule.add_mem _ h.weight g.weight)
  suffices he : P+Q = T by rw [he]; exact hT
  by_contra hn
  have hp := (W.form_positive hc.1).trace (L := L) (sub_ne_zero.mpr hn)
  have orthogonal {D : L.V →ₗ[ℂ] F.V} {z} (m : W.models J c L D z) :
      tracePair L (W.form c) (P+Q-T) D = 0 := by
    rw [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
      h.trace hc.1 m,g.trace hc.1 m,hT.trace hc.1 m,inner_add_right,sub_self]
  rw [map_sub,map_add,orthogonal h,orthogonal g,orthogonal hT] at hp
  simp at hp

theorem models.scale (h : W.models J c L P v) (z : ℝ) :
    W.models J c L ((z:ℂ) • P) ((z:ℂ) • v) := by
  have hf : (z:ℂ) • LinearMap.id ∈ L.intertwiners L.E := by intro ij u; simp
  have hg := h.natural h.1 _ hf
  rw [map_smulₛₗ,Complex.conj_ofReal,adjoint_id,LinearMap.smul_apply,id_apply,
    LinearMap.comp_smul,LinearMap.comp_id] at hg
  exact hg

variable (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D t)

include ha hb hp ht

theorem models.regular {v : L.Bundle} {P : L.Bundle →ₗ[ℂ] F.V}
    (h : W.models J c L.defining P v) (hl : L.Rational) {z : ℝ} (hz : z + p ≠ 0) :
    W.models J c L.defining (F.auxiliary L (t+z) P) (B.P L (t+z) v) := by
  have h' := (h.scaled ha hb hp ht hl z).scale (z+p)⁻¹
  have hn : (z:ℂ)+p ≠ 0 := by exact_mod_cast hz
  rw [Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,
    inv_smul_smul₀ hn,inv_smul_smul₀ hn] at h'
  exact h'
end

section
/-! ## Extension at the exceptional spectral parameter -/

theorem interpolate_test (B : Order q) (L : Space q) (v : L.Bundle) (t z : ℝ) :
    ((3:ℝ):ℂ) • B.P L (t+(z+1)) v + ((-3:ℝ):ℂ) • B.P L (t+(z+2)) v +
      B.P L (t+(z+3)) v = B.P L (t+z) v := by
  simp only [Order.P,Order.U,Order.T,Module.End.mul_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul]
  push_cast
  module

theorem interpolate_entry (E : Compact.Action p q V) (v : V) (a b : Fin q) (z : ℝ) :
    ((3:ℝ):ℂ) • quad E (1-(z+1)) a b v + ((-3:ℝ):ℂ) • quad E (1-(z+2)) a b v +
      quad E (1-(z+3)) a b v = quad E (1-z) a b v := by
  by_cases h : a = b <;> simp only [quad,h,if_true,if_false,LinearMap.zero_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply] <;>
      push_cast <;> module

theorem interpolate_aux (W : DetSpace U F) (L : Space q) (P : L.Bundle →ₗ[ℂ] F.V) (z : ℝ) :
    ((3:ℝ):ℂ) • F.auxiliary L (t+(z+1)) P + ((-3:ℝ):ℂ) • F.auxiliary L (t+(z+2)) P +
      F.auxiliary L (t+(z+3)) P = F.auxiliary L (t+z) P := by
  apply L.column_ext
  intro i v
  apply W.inj
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Coeff.auxiliary_apply,
    map_add,map_smul,map_sum,W.poly,smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ interpolate_entry _ _ _ _ z

variable (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D t)

include ha hb hp ht

theorem models.poly (hc : Normalized J c) {v : L.Bundle} {P : L.Bundle →ₗ[ℂ] F.V}
    (h : W.models J c L.defining P v) (hl : L.Rational) (z : ℝ) :
    W.models J c L.defining (F.auxiliary L z P) (B.P L z v) := by
  obtain ⟨z,rfl⟩ : ∃ s : ℝ, z = t+s := ⟨z-t,by ring⟩
  by_cases h₀ : z+p = 0
  · have h₁ := (h.regular ha hb hp ht hl (z := z+1) (by linarith)).scale 3
    have h₂ := (h.regular ha hb hp ht hl (z := z+2) (by linarith)).scale (-3)
    have h₃ := h.regular ha hb hp ht hl (z := z+3) (by linarith)
    have hh := (h₁.add hb hc h₂).add hb hc h₃
    rw [W.interpolate_aux,interpolate_test] at hh
    exact hh
  exact h.regular ha hb hp ht hl h₀

theorem correspondence (W : DetSpace U F) (J : A.Shift B t p) :
    Nonempty (Correspondence B F) := by
  obtain ⟨c,hc,he⟩ := J.comparison_generated ha hb hp ht
  have hn : Normalized J c := ⟨hc,he⟩
  refine ⟨W.form c,W.form_adj c,W.simple (W.nontrivial hb hn),W.models J c,
    fun _ hl _ hx ↦ W.realize hb hn hl hx,models.weight,models.lower,
    fun _ hm _ _ h _ hf ↦ h.natural hm _ hf,fun _ ↦ models.trace hc,
    fun hl ↦ fun {_ _} h ↦ models.poly ha hb hp ht hn h hl⟩
end

end DetSpace
end Upq.Aq

end
