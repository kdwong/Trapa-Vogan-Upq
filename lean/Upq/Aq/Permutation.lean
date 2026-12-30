import Upq.Aq.DeterminantCorrespondence

/-! # Changes of coordinates by permutation matrices -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}
open ClassicalFPP RationalComodule
namespace Permuting
variable {B : Order q} {π : Perm (Fin q)} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

/-! ## Reindexing the two lower actions -/

abbrev rename (C : Coeff q) (π : Perm (Fin q)) : Coeff q where
  V := C.V
  D i j := C.D (π i) (π j)
  P z i j := C.P z (π i) (π j)

theorem change (G : UnitaryPair p q) (X : Representations.{0} G.pair) (π : Perm (Fin q)) (r : ℤ) :
    Nonempty (((W G X).adjust r).Change (rename ((W G X).adjust r) π) 0) := by
  let e := LowerPermutation.equiv G π X
  have he (i j) (x : X.V) : e (G.units X i j x) =
      G.units X (LowerPermutation.index π p i) (LowerPermutation.index π p j) (e x) :=
    LowerPermutation.units G π X i j x
  have hh : (G.upperInvariants X).map e.toLinearMap = G.upperInvariants X := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [Submodule.mem_map_equiv,e.symm_apply_apply]
    change FixedUpper (G.units X) y ↔ FixedUpper (G.units X) (e y)
    have h (i j : Fin p) : G.units X (.inl i) (.inl j) (e y) = e (G.units X (.inl i) (.inl j) y) :=
      (he (.inl i) (.inl j) y).symm
    simp only [FixedUpper,h,map_eq_zero_iff _ e.injective]
  let f := e.ofSubmodules _ _ hh
  have hd (i j : Fin q) (x : X.V) : Axes.D (G.units X) (π i) (π j) (e x) =
      e (Axes.D (G.units X) i j x) := (he (.inr i) (.inr j) x).symm
  have hb (i j : Fin q) (x : X.V) : CB (G.units X) (π i) (π j) (e x) = e (CB (G.units X) i j x) := by
    simp [CB,Module.End.mul_apply,he,LowerPermutation.index]
  refine ⟨⟨f,?_,?_⟩⟩
  · intro i j x
    simp only [Complex.ofReal_zero,mul_zero,ite_self,zero_smul,add_zero]
    apply Subtype.ext
    change Axes.D (G.units X) (π i) (π j) (e x.val) - (if π i = π j then (r:ℂ) else 0) • e x.val =
      e (Axes.D (G.units X) i j x.val - (if i = j then (r:ℂ) else 0) • x.val)
    simp only [hd,map_sub,map_smul,Equiv.apply_eq_iff_eq]
  · intro z i j x
    rw [add_zero]
    apply Subtype.ext
    change Aux.P (G.units X) (z+r/2) (π i) (π j) (e x.val) = e (Aux.P (G.units X) (z+r/2) i j x.val)
    simp only [Aux.P,quad,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,hd,hb,
      map_sub,map_add,map_smul,Equiv.apply_eq_iff_eq]
    split <;> simp

abbrev test (L : Space q) (π : Perm (Fin q)) : Space q where
  V := L.V
  E i j := L.E (π.symm i) (π.symm j)

theorem test_action (L : Space q) (π : Perm (Fin q)) (i j : Fin q) :
    (test L π).E (π i) (π j) = L.E i j := by
  simp only [test,Equiv.symm_apply_apply]

theorem rational (hl : L.Rational) (π : Perm (Fin q)) : (test L π).Rational := by
  constructor
  · intro i j k l v
    simpa only [Equiv.apply_eq_iff_eq] using hl.bracket (π.symm i) (π.symm j) (π.symm k) (π.symm l) v
  · exact fun i j ↦ hl.hermitian (π.symm i) (π.symm j)
  · intro x
    apply Submodule.span_mono _ (hl.integral x)
    rintro v ⟨γ,hγ⟩
    exact ⟨γ ∘ π.symm,fun i ↦ hγ (π.symm i)⟩

theorem weight (h : A.Relabel B π) {x : L.V} :
    x ∈ (test L π).weight B.γ ↔ x ∈ L.weight A.γ := by
  constructor
  · intro hx i
    simpa only [test,Equiv.symm_apply_apply,h.weight] using hx (π i)
  · intro hx i
    obtain ⟨i,rfl⟩ := π.surjective i
    rw [test_action,h.weight,hx]

theorem metric (h : A.Relabel B π) (x : L.V) :
    B.H (test L π) x = A.H L x := by
  have he (i j : Fin q) (t : ℝ) :
      (test L π).exchange B.γ (π i) (π j) t = L.exchange A.γ i j t := by
    simp only [Space.exchange,Space.diff,Space.raise,h.weight,test,Equiv.symm_apply_apply]
  rw [Order.H,h.word,Order.H]
  induction A.word generalizing x with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons,Order.Crossing.permute,Order.operator,Module.End.mul_apply,he]
    exact ih _

/-! ## Reindexing the multiplicity maps -/

abbrev tensor (L : Space q) (π : Perm (Fin q)) : L.Bundle →ₗ[ℂ] (test L π).Bundle :=
  (test L π).assemble fun i ↦ L.component (π.symm i)

theorem component (L : Space q) (π : Perm (Fin q)) (i : Fin q) (v : L.Bundle) :
    (test L π).component (π i) (tensor L π v) = L.component i v := by
  rw [tensor,assemble_apply,Equiv.symm_apply_apply]

theorem intertwines (L : Space q) (π : Perm (Fin q)) :
    tensor L π ∈ (test L.defining π).intertwiners (test L π).defining.E := by
  rintro ⟨i,j⟩ v
  symm
  change (test L π).defining.E i j (tensor L π v) = tensor L π ((test L.defining π).E i j v)
  obtain ⟨i,rfl⟩ := π.surjective i
  obtain ⟨j,rfl⟩ := π.surjective j
  apply (test L π).bundle_ext
  intro k
  obtain ⟨k,rfl⟩ := π.surjective k
  rw [test_action,(test L π).defining_apply,component,component,component,L.defining_apply,test_action]
  simp only [Equiv.apply_eq_iff_eq]

theorem isometry (L : Space q) (π : Perm (Fin q)) (v : L.Bundle) :
    adjoint (tensor L π) (tensor L π v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left,(test L π).bundle_inner,L.bundle_inner v,← Equiv.sum_comp π]
  apply sum_congr rfl
  intro i _
  rw [component,component]

theorem insert (L : Space q) (π : Perm (Fin q)) (i : Fin q) (v : L.V) :
    tensor L π (L.insertAt i v) = (test L π).insertAt (π i) v := by
  apply (test L π).bundle_ext
  intro k
  obtain ⟨k,rfl⟩ := π.surjective k
  rw [component,L.insert_apply,(test L π).insert_apply]
  simp only [Equiv.apply_eq_iff_eq]

theorem poly (h : A.Relabel B π) (z : ℝ) (v : L.Bundle) :
    B.P (test L π) z (tensor L π v) = tensor L π (A.P L z v) := by
  exact h.map_polynomial (L := L) (M := test L π) LinearMap.id (tensor L π)
    (fun i j v ↦ LinearMap.congr_fun (test_action L π i j) v) (component L π) z v

theorem change_poly (h : A.Relabel B π) (U : Correspondence B C)
    (hl : L.Rational) {S x} (hs : U.represents (test L.defining π) S x) (z : ℝ) :
    U.represents (test L.defining π) ((rename C π).auxiliary L z S) (A.P L z x) := by
  have hn := rational hl π
  have hm := rational hl.defining π
  have h₁ := U.push hm hn.defining hs _ (intertwines L π)
  have h₂ := U.poly hn h₁ z
  have h₃ := U.natural hn.defining hm _ _ h₂ _ (intertwines L π)
  rw [poly h,isometry] at h₃
  suffices he : (rename C π).auxiliary L z S =
      (C.auxiliary (test L π) z (S.comp (adjoint (tensor L π)))).comp (tensor L π) by
    rw [he]
    exact h₃
  apply L.column_ext
  intro i v
  rw [Coeff.auxiliary_apply,LinearMap.comp_apply,insert,Coeff.auxiliary_apply]
  symm
  rw [← Equiv.sum_comp π]
  apply sum_congr rfl
  intro j _
  rw [LinearMap.comp_apply,← insert,isometry]

def relabel (h : A.Relabel B π) (U : Correspondence B C)
    (f : C.Change (rename C π) 0) : Correspondence A C :=
  f.transport {
    H := U.H
    adj := ⟨fun i j ↦ U.adj.lower (π i) (π j),fun z i j ↦ U.adj.poly z (π i) (π j)⟩
    simple := f.simple U.simple
    represents := fun L S x ↦ U.represents (test L π) S x
    realize := fun L hl x hx ↦ U.realize _ (rational hl π) x ((weight h).mpr hx)
    weight := fun hx ↦ (weight h).mp (U.weight hx)
    lower := by
      rintro L S x hs ⟨i,j⟩ v
      change _ = C.D (π i) (π j) (S v)
      rw [← U.lower hs (π i,π j)]
      dsimp only
      rw [test_action]
    natural := by
      intro L M hl hm S x hs g hg
      exact U.natural (rational hl π) (rational hm π) S x hs g
        (fun ij ↦ hg (π.symm ij.1,π.symm ij.2))
    trace := by
      intro L hl S T x y hs ht
      rw [← metric h]
      exact U.trace (rational hl π) hs ht
    poly := by
      intro L hl S x hs z
      exact change_poly h U hl hs z }

theorem relabel_W (h : A.Relabel B π) (U : Correspondence B ((W G X).adjust t)) :
    Nonempty (Correspondence A ((W G X).adjust t)) := by
  obtain ⟨f⟩ := change G X π t
  exact ⟨relabel h U f⟩

end Permuting
end Upq.Aq

end
