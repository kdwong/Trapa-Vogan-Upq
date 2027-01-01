import Upq.Aq.StandardRealization
import Upq.Aq.MethodResidual
import Upq.Aq.TemperedDatum
import Upq.Aq.DesignatedType
import Upq.Aq.PositiveSystems

/-! # Real induction with compact residual factor -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq
open Angular Upq.Aq.Blocks Pf.Isotropic
variable {p q h : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {D : Blocks} {d : UnitaryBlockDatum p q}

/-- Wong–Zhang, §§2.1–2.2, Method II, when the unpaired entries
are all in the upper row. The inducing representation on the remaining
compact unitary group may have arbitrary highest weight. Only one
choice of parabolic in the closed chamber is needed. -/
theorem External.realInduction (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hd : d.IsValid) (hμ : G.Lowest X ⟨d.lowestWeight,hd.2.2.2.2.2.2⟩)
    (hX : G.coords.InInducedSeries d X)
    (hr : ∀ k, (d.block k).bottomSize ≤ (d.block k).topSize) :
    ∃ (u : Fin (p-q) ≃ UpperSlot d) (κ : Weight (p-q)) (L : Space (p-q))
      (e : Fin q ≃ PairedSlot d) (N : Representations.{0} G.pair) (a : Axes p q),
      L.Simple κ ∧ (∀ i, (d.block (u i).val).content = (κ i:ℝ) + rho (p-q) i) ∧
      Antitone (fun i ↦ (characterAt d (e i)).2) ∧
      Nonempty (Induced a 1 (Fibre.differential 1
        (fun i ↦ complexCharacter (characterAt d (e i))) L) N) ∧ X.IsSubquotient N := by
  obtain ⟨E,h,rfl⟩ := Vogan.Data.recover hd
  obtain ⟨u,e,hu,he⟩ := h.axes hr
  obtain ⟨L,hl⟩ := Space.External.simple (h.dominant hr u hu)
  obtain ⟨N,a,hn,hx⟩ := h.real_series hc hi h.weight_eq hμ.1 hX
    (h.match_parameter hr u e hu he) hl
  refine ⟨u,E.residualWeight u,L,e,N,a,hl,fun i ↦
    (E.content _).trans (h.residual hr u hu i),?_,?_,hx⟩
  · exact fun i j hij ↦ div_le_div_of_nonneg_right (he hij) (by norm_num)
  rw [Fibre.complex_characters]
  change Nonempty (Induced a 1 (Fibre.principal 1
    (fun i ↦ (characterAt E.datum (e i)).1)
    (fun i ↦ 2 * (characterAt E.datum (e i)).2) L) N)
  simp only [E.paired, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hn

/-- When the residual entries are rho, the compact module is trivial.
All choices of paired axes, and all orders of the equal exponents,
yield the same subquotient. -/
theorem External.methodII (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hd : D.Labels G X) (hp : p = q+h)
    (h₁ : D.singles = Blocks.steps h) (h₂ : D.negatives = 0)
    (_hn : ∀ b ∈ D, ¬ b.IsParallelogram)
    {γ : Angular.Weight q} {ν : Fin q → ℝ} {σ : Equiv.Perm (Fin q)}
    (he : characters γ ν = D.paired) (_ha : Antitone γ)
    (_hv : ∀ i, 0 ≤ ν i) (hs : Antitone (ν ∘ σ))
    {M : Representations.{0} G.pair} (F : G.Flag M γ ν σ) :
    X.IsSubquotient M := by
  have eh : h = p-q := by omega
  subst h
  obtain ⟨d,⟨hv,hw,hX⟩,rfl⟩ := labels_iff.mp hd
  change (unordered d).singles = _ at h₁
  change (unordered d).negatives = _ at h₂
  obtain ⟨u,κ,L,e,N,a,hL,hu,he',⟨H⟩,hU⟩ :=
    External.realInduction hc hi hv hw hX (no_lower h₂)
  rw [Fibre.complex_characters] at H
  obtain rfl := residual_zero h₁ u hL.dominant hu
  obtain ⟨l,hl⟩ := trivial_residual hL
  obtain ⟨f,hγ,ht⟩ := matched_characters (d := d) he
  let ρ := e.trans f.symm
  have h₃ (i) : γ (ρ i) = (characterAt d (e i)).1 := by
    simpa [ρ] using (congrFun hγ (ρ i)).symm
  have h₄ (i) : (2 • ν) (ρ i) = 2 * (characterAt d (e i)).2 := by
    simpa [ρ] using (congrFun ht (ρ i)).symm
  have ho : Antitone (ν ∘ ρ) := by
    intro i j hij
    have h := he' hij
    have h₅ := h₄ i
    have h₆ := h₄ j
    simp only [Function.comp_apply,Pi.smul_apply,two_smul] at h₅ h₆ ⊢
    linarith
  obtain ⟨F'⟩ := F.reorder hs ho
  obtain ⟨J⟩ := H.reindex F'.a ρ h₃ h₄
  rw [mul_one] at J
  obtain ⟨K⟩ := trivial_realizes F' (L := L) l hl
  obtain ⟨iso⟩ := J.iso K
  exact subquotient_of_iso iso hU

end Upq.Aq
end
