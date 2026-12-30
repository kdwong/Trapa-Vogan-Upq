import ClassicalFPP.ComoduleHomCongr
import Upq.Aq.MatrixEuler
import ClassicalFPP.RegularHomTensor
import Upq.Aq.RangeTheorems

/-! # The constant term in the Cauchy decomposition -/

noncomputable section
open ClassicalFPP TauCeti.Comodule ClassicalFPP.RationalComodule Finset
open scoped Classical TensorProduct

namespace Upq.Aq.Cauchy
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {H : UnitaryPair p (q+2*p)} {Y : Representations.{0} H.pair}
  {x y l r : Row} {M b : ℤ} {ξ μ : Dominant p q}

/-- The flip of the two tensor factors induces an isomorphism of
the multiplicity spaces. -/
theorem symmetric (G : UnitaryPair p q) (α β γ : Dominant p q) :
    G.tensorMultiplicity α β γ = G.tensorMultiplicity β α γ := by
  let A := Fin (G.rep α).dim → ℂ
  let B := Fin (G.rep β).dim → ℂ
  let C := Fin (G.rep γ).dim → ℂ
  let R := ℂ ⊗[ℝ] G.A₀
  let := (G.rep α).action
  let := (G.rep β).action
  let := (G.rep γ).action
  let := tensorCoaction (G.rep β).action (G.rep α).action
  let := tensorCoaction (G.rep α).action (G.rep β).action
  exact (linearEquivComoduleHomCongr (LinearEquiv.refl ℂ C) (TensorProduct.comm ℂ A B)
    (Hom.id ℂ R C).map_coact
    (tensorComm_colinear (G.rep α).action (G.rep β).action G.algebraic.separates)).finrank_eq

def unitType (p q : ℕ) : Dominant p q := singleRow q (fun _ ↦ 0) antitone_const

theorem unit_entry (i : Index p q) : entry (unitType p q).val i = 0 := by
  cases i <;> simp [unitType,singleRow,entry]

theorem unit_mult (G : UnitaryPair p q) (ξ : Dominant p q) :
    G.tensorMultiplicity ξ (unitType p q) ξ = 1 := by
  exact (Upq.External.cartanProduct G _ _).2 ξ (fun i ↦ by rw [unit_entry,add_zero])

theorem unit_types (G : UnitaryPair p q) (ξ : Dominant p q) :
    types G ξ (unitType p q) = {ξ} := by
  ext μ
  rw [mem_types,mem_singleton]
  refine ⟨fun h ↦ ?_,by rintro rfl; rw [unit_mult]; exact zero_lt_one⟩
  have h' := h
  rw [symmetric G] at h'
  have he (i : Index p q) : entry μ.val i = entry ξ.val i := by
    have hu := (Upq.External.tensorWeyl G _ _ _ h i 0 0).1 (fun j _ ↦ (unit_entry j).le)
    have hl := (Upq.External.tensorWeyl G _ _ _ h' i 0 0).2 (fun j _ ↦ (unit_entry j).ge)
    rw [add_zero] at hu
    rw [zero_add] at hl
    exact le_antisymm hu hl
  exact pair_eq (funext fun i ↦ he (.inl i)) (funext fun j ↦ he (.inr j))

theorem constant_term (G : UnitaryPair p q) (X : Representations.{0} G.pair) (ξ : Dominant p q) :
    multiplicity G X ξ (unitType p q) (unitType p q) = G.multiplicity X ξ := by
  simp only [multiplicity,unit_types,sum_singleton,unit_mult,one_mul]

/-! ## Multiplicities between the two outer bounds -/

theorem identity_term (hc : X.IsHarishChandra)
    (hx : x.Decreasing) (hy : y.Decreasing) (hw : Row.Window y p (p+q) b)
    (σ : Weyl x) (τ : Weyl y)
    (h : coefficients G X b (Blattner.dot x.get σ,Blattner.dot y.get τ) ≠ 0) :
    σ = 1 ∧ τ = 1 := by
  obtain ⟨v,l,r,he,hc'⟩ := (value_pos hc).mp (Nat.pos_of_ne_zero h)
  have hu := (Row.dot_iff σ).mpr rfl
  have hv := (Row.dot_iff τ).mpr he
  exact ⟨hu.dominant hx hc'.rows.2.1.2, Row.window_identity hv hy hw (hc'.levi b)⟩

/-- If the two exterior parts of a compact weight are on opposite
sides of the central interval, the entire multiplicity is the one
tensor multiplicity of the identity term. This includes zero. -/
theorem window_multiplicity (hc : X.IsHarishChandra) (h : Pairing G X H Y b)
    {ν : Dominant p (q+2*p)} (hx : x.Label ν.val.top) (hy : y.Label ν.val.bottom)
    (hw : Row.Window y p (p+q) b) :
    H.multiplicity Y ν = value G X b x y := by
  have hx' := (hx.sorted ν.property.1).2
  have hy' := (hy.sorted ν.property.2.1).2
  apply Nat.cast_injective (R := ℤ)
  rw [(h ν x y hx hy).blattner (supported hc),Blattner.alternating,Blattner.identity_sum]
  · simp [Blattner.dot_one,coefficients]
  intro σ τ hne
  have hz := not_ne_iff.mp (mt (identity_term hc hx' hy' hw σ τ) hne)
  simp [hz]

theorem Labels.exact_multiplicity (u : Labels p q b x y) (hc : X.IsHarishChandra)
    (h : Pairing G X H Y b) {ν : Dominant p (q+2*p)}
    (hx : x.Label ν.val.top) (hy : y.Label ν.val.bottom)
    (hb : 0 ≤ b) (hv : Row.Bound u.v b) :
    H.multiplicity Y ν = multiplicity G X u.ξ u.α u.β := by
  rw [← value_eq u]
  apply window_multiplicity hc h hx hy
  obtain ⟨hl,hr⟩ := u.parts.ends b
  have hq := (u.bottom.sorted u.ξ.property.2.1).1
  rw [u.target]
  simpa only [Row.target,Row.bump,List.length_map,u.parts.1,hq] using
    Row.window hb hl hv hr

/-! ## Lemma 30.1 with equality also at types of multiplicity zero -/

theorem empty_parts (p : ℕ) :
    Row.Partitions (List.replicate p 0) (List.replicate p 0) p := by
  have h : Row.Decreasing (List.replicate p 0) := by
    simpa using Row.Label.decreasing (a := fun _ : Fin p ↦ 0) antitone_const
  have hz : ∀ z ∈ List.replicate p (0 : ℤ), z = 0 := fun _ hm ↦ (List.mem_replicate.mp hm).2
  exact ⟨by simp,by simp,⟨h,fun _ hm ↦ (hz _ hm).ge⟩,
    ⟨h,fun z hm ↦ by rw [hz z hm,neg_zero]⟩⟩

theorem wide_value (hc : X.IsHarishChandra) (h : Pairing G X H Y (M+p))
    (hx : x.Label ξ.val.top) (hy : y.Label ξ.val.bottom)
    (hb : 0 ≤ M+(p:ℤ)) (hv : Row.Bound y (M+p)) :
    ∃ ν : Dominant p (q+2*p), x.Label ν.val.top ∧ (wide p M y).Label ν.val.bottom ∧
      H.multiplicity Y ν = G.multiplicity X ξ := by
  let z : Row := List.replicate p 0
  have hz : z.Label (unitType p q).val.top := ⟨fun _ ↦ 0,by simp [z],fun _ ↦ rfl⟩
  let u : Labels p q (M+p) x (wide p M y) :=
    ⟨z,z,y,ξ,unitType p q,unitType p q,by simp [wide,z,Row.target,Row.bump],
      empty_parts p,hx,hy,hz,fun _ ↦ rfl,hz,fun _ ↦ rfl⟩
  obtain ⟨hp,hx'⟩ := hx.sorted ξ.property.1
  obtain ⟨hq,hy'⟩ := hy.sorted ξ.property.2.1
  have hw : (wide p M y).length = q+2*p := by
    simp only [wide,Row.triple,List.length_append,List.length_replicate,hq]
    omega
  obtain ⟨hl,hr⟩ := (empty_parts p).ends (M+p)
  have hd : Row.Decreasing (wide p M y) := by
    simpa only [Row.bump,List.map_replicate,zero_add,wide] using Row.sorted_triple hb hl hy' hv hr
  obtain ⟨ν,h₁,h₂⟩ := exists_label hp hw hx' hd
  exact ⟨ν,h₁,h₂,(u.exact_multiplicity hc h h₁ h₂ hb hv).trans (constant_term G X ξ)⟩

end Upq.Aq.Cauchy

namespace Upq.Aq
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}

/-- Lemma 30.1. The threshold may depend on the chosen compact type.
The second assertion uses one fixed occurring type of X. -/
theorem lemma301 (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hs : G.IntegralCharacter X) (ξ : Dominant p q) :
    ∃ N : ℤ, ∀ M ≥ N, ∀ (H : UnitaryPair p (q+2*p)) (Y : Representations.{0} H.pair),
      LowerExtension G H M X Y →
      (∃ (y : Row) (ν : Dominant p (q+2*p)), y.Label ξ.val.bottom ∧
        ν.val.top = ξ.val.top ∧ (wide p M y).Label ν.val.bottom ∧
        H.multiplicity Y ν = G.multiplicity X ξ) ∧ UpperFixed H Y := by
  obtain ⟨L,hl⟩ := spectrum_iff.mp hs
  obtain ⟨x,y,ho⟩ := some_type (G := G) hc hi
  obtain ⟨N,hN⟩ := large_exists p q x y L
  choose a ha using ξ.property.2.2.1
  choose b hb using ξ.property.2.2.2
  obtain ⟨d,_,hd⟩ := Row.bound (List.ofFn b)
  refine ⟨max N d,fun M hm H Y he ↦ ?_⟩
  have h := hN M (by omega)
  obtain ⟨hy,_,_,hpair⟩ := he.good_range hc hi hl h.gaps.good
  have hx : Row.Label (List.ofFn a) ξ.val.top := ⟨a,rfl,ha⟩
  have hv : Row.Label (List.ofFn b) ξ.val.bottom := ⟨b,rfl,hb⟩
  obtain ⟨ν,h₁,h₂,h₃⟩ := Cauchy.wide_value hc hpair hx hv
    (by have := h.gaps.1; omega) (hd.mono (by omega))
  exact ⟨⟨_,ν,hv,h₁.equal hx,h₂,h₃⟩,((Cauchy.euler hc hy hpair).enlarge ho h).2⟩

end Upq.Aq

end
