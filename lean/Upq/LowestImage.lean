import Upq.MultiplicityOperations
import Upq.GlobalRegularity

/-! # Testing the image on the copy of the lowest type -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L : Space n} {t : ℝ}

/-- Every highest vector of weight γ in the first auxiliary spaces
has a preimage modulo the radical at t. -/
def CoversHighest (A : Order n) (t : ℝ) :=
  ∀ δ, Subtract A.γ δ → ∀ L : Space n, L.Simple δ →
    ∀ x ∈ L.defining.weight A.γ, (∀ i j, i < j → L.defining.E i j x = 0) →
    ∃ y ∈ L.defining.weight A.γ, A.H L.defining (A.P L t y) = A.H L.defining x

namespace Realization
variable {F : A.Realization}

theorem column_image {S : L.Bundle →ₗ[ℂ] F.Y.Y.V} {x : L.Bundle}
    (hs : F.Represents L.defining S x) (hl : L.Rational)
    (h : ∃ y ∈ L.defining.weight A.γ, A.H L.defining (A.P L t y) = A.H L.defining x)
    (v : L.V) :
    (fun i ↦ S (L.insertAt i v)) ∈ Aux.image F.E t := by
  obtain ⟨y,hy,he⟩ := h
  obtain ⟨R,hr⟩ := F.of_vector hl.defining hy
  have hu := ((hr.polynomial hl t).eq hs hl.defining).mp he
  refine ⟨(fun i ↦ R (L.insertAt i v)),fun i ↦ hr.lower.columns_fixed i v,?_⟩
  funext i
  rw [← hu,Space.auxiliary_apply]
  rfl

variable {U : Space n} {S : U.V →ₗ[ℂ] F.Y.Y.V} {x : U.V}

theorem lowest_summand (h : A.CoversHighest t) (hu : U.Simple A.γ)
    (hk : ∀ i j, i < j → U.E i j x = 0) (hs : F.Represents U S x)
    {δ : Weight n} (hd : Subtract A.γ δ) (hl : L.Simple δ)
    (e : L.Embedding U.contragredient) (v : L.V) :
    (fun i ↦ S (U.component i (e.f v))) ∈ Aux.image F.E t := by
  obtain ⟨hw,hk'⟩ := Space.contract_highest e hl.rational hu.rational hs.weight hk
  have hh := column_image (hs.contract e hu.rational hl.rational) hl.rational
    (h δ hd L hl _ hw hk') v
  simpa only [LinearMap.comp_apply,Space.contract_insert] using hh

theorem lowest_tensor (h : A.CoversHighest t) (hu : U.Simple A.γ)
    (hk : ∀ i j, i < j → U.E i j x = 0) (hs : F.Represents U S x) (v : U.Bundle) :
    (fun i ↦ S (U.component i v)) ∈ Aux.image F.E t := by
  obtain ⟨D,hd⟩ := (Space.External.pieri hu).2
  obtain ⟨u,he⟩ := D.complete v
  have hh := Submodule.sum_mem (Aux.image F.E t) (t := Finset.univ)
    (fun j _ ↦ lowest_summand h hu hk hs (hd.1 j) (D.simple j) (D.emb j) (u j))
  convert hh using 1
  funext i
  rw [he,map_sum,map_sum,Finset.sum_apply]

end Realization
end Upq.Angular.Order
