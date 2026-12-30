import Upq.Aq.CompactIntegration

/-! # The compact stabilizer of an isotropic flag

The diagonal torus acts simultaneously on the paired axes. The
unitary group on the remaining upper axes acts on the inducing type. -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}
open scoped InnerProductSpace
namespace Isotropic
open CompactWeights
variable {h : ℕ} {hp : q+h = p} {γ : Weight q} {δ : Weight h}
  {A : Space p} {B : Space q} {D : Space h}

section
def axis (hp : q+h = p) (i : Fin q) : Fin p :=
  finCongr hp (finSumFinEquiv (.inl i))
def free (hp : q+h = p) (j : Fin h) : Fin p :=
  finCongr hp (finSumFinEquiv (.inr j))

/-- Intertwiners on restriction to the compact stabilizer. -/
structure Covariant (hp : q+h = p) (γ : Weight q) (A : Space p)
    (B : Space q) (D : Space h) (T : A.V →ₗ[ℂ] B.V →ₗ[ℂ] D.V) : Prop where
  paired : ∀ i x y, T (A.E (axis hp i) (axis hp i) x) y + T x (B.E i i y) =
    (γ i:ℂ) • T x y
  unpaired : ∀ i j x y, T (A.E (free hp i) (free hp j) x) y = D.E i j (T x y)

variable {T : A.V →ₗ[ℂ] B.V →ₗ[ℂ] D.V}

def values (T : A.V →ₗ[ℂ] B.V →ₗ[ℂ] D.V) :=
  Submodule.span ℂ {z | ∃ x y, z = T x y}

theorem Covariant.full (hc : Covariant hp γ A B D T) (hd : D.Simple δ) (ht : T ≠ 0) :
    values T = ⊤ := by
  apply hd.irreducible
  · apply Space.Stable.span
    rintro i j _ ⟨x,y,rfl⟩
    exact Submodule.subset_span ⟨_,_,(hc.unpaired i j x y).symm⟩
  intro h
  apply ht
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hm : T x y ∈ values T := Submodule.subset_span ⟨x,y,rfl⟩
  rw [h] at hm
  exact hm

theorem detect (ha : A.Rational) {f : A.V →ₗ[ℂ] ℂ} {x : A.V} (hx : f x ≠ 0) :
    ∃ a v, v ∈ A.weight a ∧ f v ≠ 0 := by
  by_contra! hn
  apply hx
  have le : Submodule.span ℂ {v | ∃ a, v ∈ A.weight a} ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro v ⟨a,h⟩
    exact hn a v h
  exact le (ha.integral x)

theorem Covariant.pairing (hc : Covariant hp γ A B D T) (ha : A.Rational)
    (hb : B.Rational) (hd : D.Simple δ) (ht : T ≠ 0) {v : D.V} (hv : v ≠ 0) :
    ∃ a x b y, x ∈ A.weight a ∧ y ∈ B.weight b ∧ ⟪v,T x y⟫_ℂ ≠ 0 := by
  have hh : ∃ x y, ⟪v,T x y⟫_ℂ ≠ 0 := by
    by_contra! hn
    have hm : v ∈ values T := by rw [hc.full hd ht]; exact Submodule.mem_top
    have hz : values T ≤ LinearMap.ker (innerSL ℂ v).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,rfl⟩
      exact hn x y
    exact hv (inner_self_eq_zero.mp (hz hm))
  obtain ⟨x,y,hxy⟩ := hh
  let f := (innerSL ℂ v).toLinearMap
  obtain ⟨a,u,ha,hu⟩ := detect ha (f := f.comp (T.flip y)) (x := x) hxy
  obtain ⟨b,w,hb,hw⟩ := detect hb (f := f.comp (T u)) (x := y) hu
  exact ⟨a,u,b,w,ha,hb,hw⟩
end

section
variable {T : A.V →ₗ[ℂ] B.V →ₗ[ℂ] D.V}

theorem Covariant.torus (hc : Covariant hp γ A B D T) (ha : A.Rational)
    (hb : B.Rational) (hd : D.Simple δ) (ht : T ≠ 0) :
    ∃ (a : Weight p) (b : Weight q),
      (∃ x ∈ A.weight a, x ≠ 0) ∧ (∃ y ∈ B.weight b, y ≠ 0) ∧
      (∀ i, a (axis hp i) + b i = γ i) ∧ (∀ j, a (free hp j) = δ j) := by
  obtain ⟨v,hv,hne,_⟩ := hd.highest
  obtain ⟨a,x,b,y,hx,hy,he⟩ := hc.pairing ha hb hd ht hne
  have hxy : T x y ≠ 0 := fun h ↦ he (by rw [h,inner_zero_right])
  refine ⟨a,b,⟨x,hx,fun h ↦ hxy (by rw [h,map_zero]; rfl)⟩,
    ⟨y,hy,fun h ↦ hxy (by rw [h,map_zero])⟩,?_,?_⟩
  · intro i
    have h := hc.paired i x y
    rw [hx _,hy _,map_smul,LinearMap.smul_apply,map_smul,← add_smul] at h
    exact_mod_cast (smul_left_injective ℂ hxy h)
  intro j
  have h := congrArg (fun z ↦ inner ℂ v z) (hc.unpaired j j x y)
  rw [hx _,map_smul,LinearMap.smul_apply,inner_smul_right,← hd.rational.hermitian,
    hv _,inner_smul_left,map_intCast] at h
  exact_mod_cast mul_right_cancel₀ he h

theorem occurs {a : Weight p} (x : (typeOf p L).V)
    (hx : x ∈ (typeOf p L).weight a) (hn : x ≠ 0) : K p L (enum a) ≠ 0 := by
  have : Nontrivial ((typeOf p L).weight a) := ⟨⟨⟨x,hx⟩,0,fun h ↦ hn (Subtype.ext_iff.mp h)⟩⟩
  rw [← multiplicity]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := ↥((typeOf p L).weight a))).ne'

theorem split_axis (hp : q+h = p) (a : Weight p) :
    enum a = enum (a ∘ axis hp) + enum (a ∘ free hp) := by
  let e : Fin q ⊕ Fin h ≃ Fin p := finSumFinEquiv.trans (finCongr hp)
  rw [← enum_comp e a,enum_sum]
  rfl

theorem necessary (hd : D.Simple δ)
    {T : (typeOf p L).V →ₗ[ℂ] (typeOf q E).V →ₗ[ℂ] D.V}
    (hT : Covariant hp γ (typeOf p L) (typeOf q E) D T) (ht : T ≠ 0) :
    ∃ a b : Weight q, K p L (enum a + enum δ) ≠ 0 ∧ K q E (enum b) ≠ 0 ∧
      ∀ i, a i + b i = γ i := by
  obtain ⟨a,b,⟨x,hx,hn⟩,⟨y,hy,hm⟩,ht,hr⟩ := hT.torus
    (CompactWeights.simple p L).rational (CompactWeights.simple q E).rational hd ht
  have hk := occurs x hx hn
  rw [split_axis hp,show a ∘ free hp = δ from funext hr] at hk
  exact ⟨_,_,hk,occurs y hy hm,ht⟩
end

end Isotropic
end Upq.Aq.Pf

end
