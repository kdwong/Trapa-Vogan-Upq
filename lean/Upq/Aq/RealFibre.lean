import Upq.Aq.RealWeights

/-! # Weights and invariant subspaces of the inducing fibre -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

abbrev Units (q h : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  AllSlots q h → AllSlots q h → Module.End ℂ V

namespace Fibre
variable {D : Units q h V}

def WeightVector (D : Units q h V) (x : AllSlots q h → ℤ) (v : V) : Prop :=
  ∀ i, D i i v = (x i : ℂ) • v

def move (x : AllSlots q h → ℤ) (i j : AllSlots q h) :=
  fun k ↦ x k + (if k = i then 1 else 0) - (if k = j then 1 else 0)

/-- Only the diagonal weight shifts and the residual compact Lie
bracket are needed to decompose the fibre. -/
structure Integral (σ : Perm (Fin q)) (D : Units q h V) : Prop where
  span : ∀ v, v ∈ Submodule.span ℂ {u | ∃ x, WeightVector D x u}
  shift : ∀ i j, level σ i ≤ level σ j → ∀ x v,
    WeightVector D x v → WeightVector D (move x i j) (D i j v)
  bracket : ∀ i j k l : Fin h, ∀ v,
    D (rest i) (rest j) (D (rest k) (rest l) v) -
      D (rest k) (rest l) (D (rest i) (rest j) v) =
      (if j = k then D (rest i) (rest l) v else 0) -
      (if i = l then D (rest k) (rest j) v else 0)

def Stable (σ : Perm (Fin q)) (D : Units q h V) (S : Submodule ℂ V) : Prop :=
  ∀ i j, level σ i ≤ level σ j → ∀ v ∈ S, D i j v ∈ S

def restrict {S : Submodule ℂ V} (hs : Stable σ D S) : Units q h S :=
  fun i j ↦ if e : level σ i ≤ level σ j then (D i j).restrict (hs _ _ e) else 0

theorem restrict_apply {S : Submodule ℂ V} (hs : Stable σ D S) {i j}
    (hij : level σ i ≤ level σ j) (v : S) :
    (restrict hs i j v).val = D i j v.val := by
  rw [restrict,dif_pos hij]
  rfl

theorem restrict_weight {S : Submodule ℂ V} (hs : Stable σ D S) {v : S} :
    WeightVector (restrict hs) x v ↔ WeightVector D x v.val := by
  constructor
  · intro hw i
    rw [← restrict_apply hs (le_refl _) v,hw i]; rfl
  intro hw i
  exact Subtype.ext ((restrict_apply hs le_rfl v).trans (hw i))

theorem integral_subspace {ι : Type} (d : ι → Module.End ℂ V)
    {S : Submodule ℂ V} (hs : ∀ i v, v ∈ S → d i v ∈ S)
    (hd : ∀ v, v ∈ Submodule.span ℂ {u | ∃ b : ι → ℤ, ∀ i, d i u = (b i:ℂ) • u})
    (v : S) (R : Submodule ℂ S)
    (hr : ∀ y : S, ∀ b : ι → ℤ, (∀ i, d i y.val = (b i:ℂ) • y.val) → y ∈ R) : v ∈ R := by
  let W := R.map S.subtype
  suffices v.val ∈ W by
    obtain ⟨w,hw,he⟩ := this
    exact (Subtype.ext he : w = v) ▸ hw
  by_contra hn
  obtain ⟨a,y,hy,hny,h⟩ := Compact.Split.separate d
    hs
    (fun w hw ↦ by obtain ⟨b,hb⟩ := hw; exact ⟨fun i ↦ (b i:ℂ),hb⟩)
    (hd v.val) v.property hn
  have he : ∀ i, d i y = a i • y := Compact.Split.mem_eig.mp
    (Submodule.span_le.mpr (fun z hz ↦ Compact.Split.mem_eig.mpr hz.2) h)
  have h₀ : ∃ z, z ≠ 0 ∧ (∃ b : ι → ℤ, ∀ i, d i z = (b i:ℂ) • z) ∧ ∀ i, d i z = a i • z := by
    by_contra hh
    apply hny
    refine Submodule.span_le.mpr ?_ h
    rintro z ⟨hz,he⟩
    by_cases hn : z = 0
    · exact hn.symm ▸ W.zero_mem
    exact False.elim (hh ⟨z,hn,hz,he⟩)
  obtain ⟨z,hz,⟨b,hb⟩,he'⟩ := h₀
  refine hny ⟨⟨y,hy⟩,hr _ b ?_,rfl⟩
  intro i
  change d i y = _
  rw [he i,smul_left_injective ℂ hz ((he' i).symm.trans (hb i))]

theorem Integral.restrict {S : Submodule ℂ V} (hd : Integral σ D) (hs : Stable σ D S) :
    Integral σ (Fibre.restrict hs) := by
  refine ⟨?_,?_,?_⟩
  · intro v
    refine integral_subspace (fun i ↦ D i i) (fun i ↦ hs i i le_rfl) hd.span v _ ?_
    exact fun _ b hb ↦ Submodule.subset_span ⟨b,(restrict_weight hs).mpr hb⟩
  · intro i j e a v hv
    rw [restrict_weight,restrict_apply hs e]
    exact hd.shift i j e _ _ ((restrict_weight hs).mp hv)
  · intro i j k l v
    apply Subtype.ext
    have h (i j : Fin h) : level σ (rest (q := q) i) ≤ level σ (rest j) := le_rfl
    split_ifs <;> simp only [Submodule.coe_sub,restrict_apply hs (h _ _),Submodule.coe_zero] <;>
      simpa [*] using hd.bracket i j k l v.val

def residual (D : Units q h V) : Compact.Action 0 h V
  | .inr i, .inr j => D (rest i) (rest j)
  | _, _ => 0

theorem Integral.rational [FiniteDimensional ℂ V] (hd : Integral σ D) :
    Compact.Rational (residual D) := by
  refine ⟨?_,fun v ↦ ⟨⊤,Submodule.mem_top,fun _ _ _ _ _ ↦ Submodule.mem_top,
    inferInstance⟩,?_⟩
  · rintro (i|i) (j|j) (k|k) (l|l) _ _ v <;>
      first | exact i.elim0 | exact j.elim0 | exact k.elim0 | exact l.elim0 | skip
    simpa [residual] using hd.bracket i j k l v
  intro v
  refine Submodule.span_mono ?_ (hd.span v)
  rintro y ⟨a,ha⟩
  refine ⟨Sum.elim Fin.elim0 (a ∘ rest),?_⟩
  rintro (i|i)
  · exact i.elim0
  exact ha _

end Fibre

end Upq.Aq.Pf.Isotropic
end
