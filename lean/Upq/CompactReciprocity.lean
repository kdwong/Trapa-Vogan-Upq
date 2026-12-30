import Upq.CompactIntegral
import Upq.Interpolation

/-! # The compact induction of the paired circle character -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {a : Axes p n}

open scoped InnerProductSpace
open Upq.Compact

abbrev lowerMaps (L : Space n) (G : UnitaryPair p n) (T : Representations.{0} G.pair) :=
  BalancedTensor.intertwiners (diagonalUnits (L.inflate p)) (diagonalUnits (G.units T))

/-- On a simple lower type, evaluation at a nonzero highest vector
identifies the space of compact maps with the highest weight space. -/
theorem lowerMaps_finrank (ht : T.IsHarishChandra) (L : Space n) {δ : Angular.Weight n}
    (h : L.Simple δ) :
    G.multiplicity T (dominantLower p h.dominant) = Module.finrank ℂ (lowerMaps L G T) := by
  let μ := dominantLower p h.dominant
  obtain ⟨hr, hm⟩ := External.hcDifferential G T ht
  rw [(hm μ).2]
  obtain ⟨v,hv,hn,hk⟩ := h.highest
  have hv' : v ∈ highest (L.inflate p) μ := by
    rintro (i|i) (j|j) hij
    · simp [Space.inflate,μ,dominantLower,lowerType]
    · exact False.elim hij
    · exact False.elim hij
    change i ≤ j at hij
    rcases hij.eq_or_lt with rfl|e
    · simp [Space.inflate,hv i,μ,dominantLower,lowerType]
    · simp [Space.inflate,hk i j e,e.ne]
  let e : lowerMaps L G T →ₗ[ℂ] G.hw T μ :=
    { toFun := fun S ↦ ⟨S.val v, Intertwines.map_highest S.property hv'⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro S hs
    have hl : LowerMap L (G.units T) S.val := S.property
    have stable : L.Stable (LinearMap.ker S.val) := by
      intro i j x hx
      rw [LinearMap.mem_ker, ← hl.equiv, LinearMap.mem_ker.mp hx, map_zero]
    have hz : S.val v = 0 := congrArg Subtype.val hs
    exact Subtype.ext (LinearMap.ext fun w ↦ h.mem_stable stable hn hz w)
  have hs : Function.Surjective e := by
    intro x
    by_cases hx : x.val = 0
    · exact ⟨0,Subtype.ext hx.symm⟩
    obtain ⟨S,hl,hj,_⟩ := External.lowerCopy hr h ⊤ (fun _ _ _ _ _ ↦ Submodule.mem_top)
      (Submodule.mem_top (x := x.val)) x.property hx
    have hn' : S v ≠ 0 := fun he ↦ hn (hj (he.trans (map_zero S).symm))
    obtain ⟨R,hi,he⟩ := External.highestHom hr (Intertwines.map_highest hl hv') hn' x.property
    exact ⟨⟨R.comp S,hl.comp hi⟩,Subtype.ext he⟩
  exact (LinearEquiv.ofBijective e ⟨hi,hs⟩).finrank_eq.symm

/-- Restriction of evaluation to the inducing weight gives the dual
of that weight space. Injectivity uses the uniqueness in compact induction. -/
theorem External.inducedMultiplicity (ht : T.IsHarishChandra) {ev : T.V →ₗ[ℂ] ℂ}
    (hc : a.CompactInduction (G.units T) γ ev) (L : Space n) (δ : Angular.Weight n)
    (h : L.Simple δ) :
    G.multiplicity T (dominantLower p h.dominant) = Module.finrank ℂ (L.weight γ) := by
  let e : lowerMaps L G T →ₗ[ℂ] Module.Dual ℂ (L.weight γ) :=
    { toFun := fun S ↦ ev.comp (S.val.comp (L.weight γ).subtype)
      map_add' := by intro S R; ext; simp
      map_smul' := by intro c S; ext; simp }
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro S hs
    obtain ⟨x,hl,hx,he⟩ := Picture.riesz_eval hc h.rational S.val S.property
    have hz : ev (S.val x) = 0 := LinearMap.congr_fun hs ⟨x,hx⟩
    rw [he,inner_self_eq_zero] at hz
    have hz' : a.Levi (L.inflate p) γ 0 := by
      constructor <;> intros <;> simp
    apply Subtype.ext
    apply (hc.2 L.V _ (Space.inflate_rational h.rational p) 0 hz').unique
    · exact ⟨hl,LinearMap.ext fun v ↦ by simp [he,hz]⟩
    · exact ⟨(lowerMaps L G T).zero_mem,by simp⟩
  have hs : Function.Surjective e := by
    intro f
    let x := (InnerProductSpace.toDual ℂ (L.weight γ)).symm (LinearMap.toContinuousLinearMap f)
    obtain ⟨S,hl,_,he⟩ := Picture.lift_eval hc h.rational x.val x.property
    refine ⟨⟨S,hl⟩,LinearMap.ext fun v ↦ ?_⟩
    change ev (S v.val) = f v
    rw [he]
    exact InnerProductSpace.toDual_symm_apply (x := v) (y := LinearMap.toContinuousLinearMap f)
  rw [lowerMaps_finrank (G := G) ht L h,(LinearEquiv.ofBijective e ⟨hi,hs⟩).finrank_eq]
  exact Subspace.dual_finrank_eq

theorem Picture.reciprocity {C : Picture G T γ} (ht : T.IsHarishChandra)
    (hc : a.CompactInduction (G.units T) γ C.ev) (ha : C.Averaged) : C.Reciprocity where
  riesz _ hl S hs := riesz hc hl S hs
  lift _ hl x hx := lift hc hl x hx
  pairing _ hl _ _ _ _ hs hr := trace_integral ha ht hl hs hr
  multiplicity := External.inducedMultiplicity ht hc

end Upq
