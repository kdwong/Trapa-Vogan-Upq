import Upq.Aq.RankBound

/-! # Reflection of the two coefficient actions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Aq
open Angular Angular.Space
variable {p q d : ℕ} {C : Coeff q} {A : Order q} {L M : Space q} {t : ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p q V}

namespace Coeff

abbrev reflected (C : Coeff q) : Coeff q where
  V := C.V
  D i j := -C.D j.rev i.rev
  P z i j := C.P (1-q-z) j.rev i.rev

theorem Simple.reflect (h : C.Simple) : C.reflected.Simple := by
  refine ⟨h.1,fun S hs ↦ h.2 S ?_⟩
  constructor
  · intro i j v hv
    have he := S.neg_mem (hs.1 j.rev i.rev v hv)
    change -(-C.D i.rev.rev j.rev.rev v) ∈ S at he
    simpa only [Fin.rev_rev,neg_neg] using he
  · intro z i j v hv
    have he := hs.2 (1-q-z) j.rev i.rev v hv
    change C.P (1-q-(1-q-z)) i.rev.rev j.rev.rev v ∈ S at he
    simpa only [Fin.rev_rev,sub_sub_cancel] using he

theorem Adjoint.reflect {H : Sesqui C.V} (h : C.Adjoint H) : C.reflected.Adjoint H := by
  constructor
  · intro i j x y
    change H (-C.D j.rev i.rev x) y = H x (-C.D i.rev j.rev y)
    rw [map_neg,LinearMap.neg_apply,map_neg,h.lower]
  · exact fun _ _ _ _ _ ↦ h.poly _ _ _ _ _

end Coeff

theorem compact_reflect (L M : Space q) (f : L.V →ₗ[ℂ] M.V) (hf : f ∈ L.intertwiners M.E) :
    f ∈ L.reflected.intertwiners M.reflected.E := by
  rintro ⟨i,j⟩ x
  rw [reflected_apply,reflected_apply,map_neg,hf (j.rev,i.rev)]

theorem compact_double (L : Space q) : LinearMap.id ∈ L.reflected.reflected.intertwiners L.E := by
  rintro ⟨i,j⟩ x
  simp

theorem reflected_weight_iff {x : L.V} :
    x ∈ L.reflected.weight A.γ ↔ x ∈ L.weight A.reflected.γ := by
  rw [Order.γ_reflected]
  constructor
  · intro h
    exact map_weight _ (fun i j v ↦ (compact_double L (i,j) v).symm) (L.reflected.reflected_weight h)
  · intro h
    simpa only [opposite_opposite] using L.reflected_weight h

theorem reflected_H (hl : L.Rational) {x : L.V} (hx : x ∈ L.reflected.weight A.γ) :
    A.reflected.H L x = A.H L.reflected x := by
  have he := opposition_map hl.reflect.reflect hl _ (fun i j v ↦ (compact_double L (i,j) v).symm) A.reflected x
  rw [A.opposite_H _ hl.reflect _ hx] at he
  exact he

theorem rev_defining (L : Space q) :
    L.reverseAux ∈ L.defining.reflected.intertwiners L.reflected.contragredient.E := by
  rintro ⟨i,j⟩ x
  apply L.reflected.bundle_ext
  intro k
  rw [contragredient_apply,reverseAux_apply,reflected_apply,reverseAux_apply,
    reverseAux_apply,reflected_apply,map_neg,defining_apply]
  simp only [Fin.rev_involutive.injective.eq_iff]
  abel

theorem rev_contra (L : Space q) :
    L.backAux ∈ L.reflected.contragredient.intertwiners L.defining.reflected.E := by
  rintro ⟨i,j⟩ x
  rw [← L.reverse_back x,← rev_defining L (i,j),L.back_reverse,L.back_reverse]

theorem reverse_adjoint (L : Space q) : adjoint L.reverseAux = L.backAux := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,← L.reverseAux_inner _ y,L.reverse_back]

theorem reverse_insert (L : Space q) (i : Fin q) (v : L.V) :
    L.reverseAux (L.insertAt i v) = L.reflected.insertAt i.rev v := by
  apply L.reflected.bundle_ext
  intro k
  rw [reverseAux_apply,insert_apply,insert_apply]
  simp only [Fin.rev_involutive.eq_iff]

theorem rev_P (L : Space q) (A : Order q) (z : ℝ) (x : L.Bundle) :
    A.reflected.P L z x = L.backAux (A.Q L.reflected z (L.reverseAux x)) := by
  have he := tensor_polynomial (L := L.reflected.reflected) (N := L) LinearMap.id
    (fun i j v ↦ (compact_double L (i,j) v).symm) A.reflected z (L.backAux (L.reverseAux x))
  have hi (v : L.Bundle) : L.reflected.reflected.tensorMap L LinearMap.id v = v := by
    apply L.bundle_ext
    intro i
    rw [tensor_component]
    rfl
  rw [hi,hi,show L.backAux = L.reflected.reverseAux from rfl,A.reflected_P] at he
  rw [L.back_reverse] at he
  exact he

/-! ## The reflected polynomial on multiplicity spaces -/

namespace Correspondence

theorem rev_poly (U : Correspondence A C) (hl : L.Rational)
    {S : L.Bundle →ₗ[ℂ] C.V} {x} (hs : U.represents L.defining.reflected S x) (z : ℝ) :
    U.represents L.defining.reflected (C.reflected.auxiliary L z S) (A.reflected.P L z x) := by
  have h₁ := U.push hl.defining.reflect hl.reflect.contragredient hs _ (rev_defining L)
  rw [reverse_adjoint] at h₁
  obtain ⟨R,hr,he⟩ := U.dual hl.reflect h₁ z
  have h₂ := U.natural hl.reflect.contragredient hl.defining.reflect _ _ hr _ (rev_defining L)
  rw [reverse_adjoint,← rev_P] at h₂
  suffices ht : C.reflected.auxiliary L z S = R.comp L.reverseAux by rw [ht]; exact h₂
  apply L.column_ext
  intro i v
  rw [Coeff.auxiliary_apply,comp_apply,reverse_insert,he]
  symm
  rw [← Equiv.sum_comp (Fin.revPerm (n := q))]
  apply sum_congr rfl
  intro j _
  change C.P _ j.rev i.rev (S (L.backAux (L.reflected.insertAt j.rev v))) = _
  rw [← reverse_insert,L.back_reverse]

def reflect (U : Correspondence A C) : Correspondence A.reflected C.reflected where
  H := U.H
  adj := U.adj.reflect
  simple := U.simple.reflect
  represents L S x := U.represents L.reflected S x
  realize L hl x hx := U.realize _ hl.reflect x (reflected_weight_iff.mpr hx)
  weight h := reflected_weight_iff.mp (U.weight h)
  lower := by
    rintro L S x h ⟨i,j⟩ v
    change _ = -C.D j.rev i.rev (S v)
    rw [← U.lower h (j.rev,i.rev),reflected_apply,Fin.rev_rev,Fin.rev_rev,map_neg,neg_neg]
  natural := by
    intro L M hl hm S x h f hf
    exact U.natural hl.reflect hm.reflect S x h f (compact_reflect M L _ hf)
  trace := by
    intro L hl S T x y hs ht
    rw [reflected_H hl (U.weight ht)]
    exact U.trace hl.reflect hs ht
  poly := by
    intro L hl S x h z
    exact U.rev_poly hl h z

end Correspondence

namespace Minor

def flipIndex : Perm (Index p q) := Equiv.sumCongr (Equiv.refl _) Fin.revPerm

abbrev transpose (E : Compact.Action p q V) : Compact.Action p q V :=
  fun i j ↦ - E (flipIndex j) (flipIndex i)

theorem transpose_units (h : TensorPair.MatrixUnits E) :
    TensorPair.MatrixUnits (transpose E) := by
  intro i j k l x
  simp only [transpose,LinearMap.neg_apply,map_neg,neg_neg]
  rw [h]
  simp only [Equiv.apply_eq_iff_eq]
  by_cases hi : i = l <;> by_cases hj : j = k <;> simp [hi,hj]
  abel

theorem flip_sign (i : Index p q) : sign (flipIndex i) = sign i := by cases i <;> rfl

theorem transpose_adjoint {K : Sesqui V} (h : TensorPair.UnitAdjoint E sign K) :
    TensorPair.UnitAdjoint (transpose E) sign K := by
  intro i j x y
  simp only [transpose,LinearMap.neg_apply,map_neg,smul_neg]
  rw [h,flip_sign,flip_sign,mul_comm (sign j)]

theorem transpose_quad (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (z : ℝ) (i j : Fin q) :
    quad (transpose E) z i j v = quad E (p-z) j.rev i.rev v := by
  have he : CB (transpose E) i j v =
      CB E j.rev i.rev v - (p:ℂ) • D E j.rev i.rev v := by
    rw [← opposite_sum h hv]
    simp only [CB,LinearMap.sum_apply,Module.End.mul_apply,transpose,LinearMap.neg_apply,
      map_neg,neg_neg]
    rfl
  have hd : Axes.D (transpose E) i j v = -D E j.rev i.rev v := rfl
  simp only [quad,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,he,hd,
    Fin.rev_involutive.injective.eq_iff,Complex.ofReal_sub,Complex.ofReal_natCast]
  by_cases hij : i = j
  · subst j
    simp only [if_true,LinearMap.smul_apply,Module.End.one_apply,Axes.D,D]
    module
  · simp only [if_neg hij,if_neg (Ne.symm hij),LinearMap.zero_apply,Axes.D,D]
    module

end Minor

section
/-! ## The two rank bounds of Section 29 -/

open ClassicalFPP

def Realization.reflect (U : Realization A C E t) :
    Realization A.reflected C.reflected (Minor.transpose E) (origin p q-t) where
  toCorrespondence := U.toCorrespondence.reflect
  K := U.K
  positive := U.positive
  units := Minor.transpose_units U.units
  unitAdjoint := Minor.transpose_adjoint U.unitAdjoint
  ι := U.ι
  inj := U.inj
  metric := U.metric
  fixed x i j := by
    change -E (.inl j) (.inl i) (U.ι x) = 0
    rw [U.fixed x j i,neg_zero]
  coeff z i j x := by
    change U.ι (C.P (1-q-(((origin p q-t:ℤ):ℝ)-z)) j.rev i.rev x) = _
    rw [Minor.transpose_quad U.units (U.fixed x),
      show 1-(q:ℝ)-(((origin p q-t:ℤ):ℝ)-z) = (t:ℝ)-(p-z) by unfold origin; push_cast; ring,U.coeff]

variable {G : UnitaryPair p q} {X : Representations.{0} G.pair} {D S R : Rows} {r s : ℕ}

theorem unitary_realization (ha : A.Presents D)
    (U : Correspondence A ((W G X).adjust (origin p q-t*2)))
    (hu : X.IsUnitarizable G.context.conjugation) :
    ∃ F : Realization A ((W G X).adjust (origin p q-t*2)) (G.units X) t,
      F.ι = incl G X (origin p q-t*2) := by
  obtain ⟨K,hk,he⟩ := U.normalized_form ha hu
  refine ⟨{ toCorrespondence := U
            K := K.toForm
            positive := hk
            units := G.matrix_units X
            unitAdjoint := G.units_adjoint X K
            ι := incl G X _
            inj := Subtype.val_injective
            metric := he
            fixed := fun x ↦ x.property
            coeff := ?_ },rfl⟩
  · intro z i j x
    change quad (G.units X) (offset p q - (t-z + ((origin p q-t*2:ℤ):ℝ)/2)) i j x.val = _
    rw [show offset p q - (t-z + ((origin p q-t*2:ℤ):ℝ)/2) = z by
      unfold offset origin; push_cast; ring]
    rfl

theorem Represents.at_zero (hx : Represents G X D (origin p q))
    (hu : X.IsUnitarizable G.context.conjugation) (ha : A.Presents D) :
    Nonempty (Realization A ((W G X).adjust (origin p q)) (G.units X) 0) := by
  obtain ⟨U⟩ := hx.2 A ha
  have he := unitary_realization (t := 0) ha (G := G) (X := X) (by simpa using U) hu
  obtain ⟨F,_⟩ := he
  simp only [zero_mul,sub_zero] at F
  exact ⟨F⟩

theorem Represents.bounds (hx : Represents G X D (origin p q))
    (hu : X.IsUnitarizable G.context.conjugation)
    (hr : Chain D 0 S r) (hs : Chain (dual D) (origin p q) R s) : r ≤ p ∧ s ≤ p := by
  have hp : Opposition.positive D := hx.positive hu
  obtain ⟨h₁,h₂⟩ := hx.signs hu
  constructor
  · obtain ⟨n,A,B,ha,hb,⟨H⟩⟩ := hr.alignment
    have hn := (A.card _ ha).symm.trans hx.1
    subst n
    obtain ⟨F⟩ := hx.at_zero hu ha
    obtain ⟨U⟩ := H.shift ha hb
    exact F.rank_bound ha hb hp h₁ U
  · obtain ⟨n,A,B,ha,hb,⟨H⟩⟩ := hs.alignment
    have ha' := ha.reflect
    rw [dual_dual] at ha'
    have hn := (A.reflected.card _ ha').symm.trans hx.1
    subst n
    obtain ⟨F⟩ := hx.at_zero hu ha'
    have J := F.reflect
    rw [sub_zero,Order.reflected_twice] at J
    obtain ⟨U⟩ := H.shift ha hb
    exact J.rank_bound ha hb ((Opposition.dual_positive _).mpr hp) h₂ U
end

end Upq.Aq

end
