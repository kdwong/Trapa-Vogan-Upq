import ClassicalFPP.SplitSymplecticProjection

/-! The chamber projection and the signed contents in Lemma 4.1.
Indices in `Fin n` start at zero, so the shifted site is
`μ i + n - 1 - 2 * i.val`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

open scoped BigOperators

namespace ClassicalFPP.SectionFour

/-- The coordinates of `μ + 2ρ_c` for the standard positive compact roots. -/
def site {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℤ :=
  μ i + (n : ℤ) - 1 - 2 * i.val

/-- The multiset of absolute shifted sites, with their multiplicities. -/
def absoluteSites {n : ℕ} (μ : Fin n → ℤ) : Multiset ℕ :=
  Finset.univ.val.map (fun i ↦ (site μ i).natAbs)

/-- The signed expression on the right hand side of Lemma 4.1. -/
def signedContent {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) : ℝ :=
  (Int.sign (site μ i) : ℝ) * splitSymplecticContent (absoluteSites μ) (site μ i).natAbs

/-- Euclidean projection onto the closed type C chamber in its standard
orthonormal coordinates. -/
def IsChamberProjection {n : ℕ} (b : Fin n → ℕ) (p : Fin n → ℝ) : Prop :=
  Antitone p ∧ (∀ i, 0 ≤ p i) ∧
    ∀ x : Fin n → ℝ, Antitone x → (∀ i, 0 ≤ x i) →
      (∑ i, (p i - ((b i : ℝ) - n + i.val)) ^ 2) ≤
        ∑ i, (x i - ((b i : ℝ) - n + i.val)) ^ 2

/-- The compact parameter is obtained by ordering the absolute sites,
subtracting `ρ = (n,n-1,…,1)`, projecting onto the closed dominant chamber,
and restoring the signs and positions of the original sites. -/
def IsCompactParameter {n : ℕ} (μ : Fin n → ℤ) (c : Fin n → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin n),
    Antitone (fun i ↦ (site μ (e i)).natAbs) ∧
      ∃ p : Fin n → ℝ, IsChamberProjection (fun i ↦ (site μ (e i)).natAbs) p ∧
        ∀ i, c (e i) = (Int.sign (site μ (e i)) : ℝ) * p i

private theorem projection_unique {n : ℕ} (b : Fin n → ℕ) (p q : Fin n → ℝ)
    (hp : Antitone p) (hp₀ : ∀ i, 0 ≤ p i)
    (hproj : ∀ x : Fin n → ℝ, Antitone x → (∀ i, 0 ≤ x i) →
      (∑ i, (p i - ((b i : ℝ) - n + i.val)) ^ 2) + (∑ i, (x i - p i) ^ 2) ≤
        ∑ i, (x i - ((b i : ℝ) - n + i.val)) ^ 2)
    (hq : IsChamberProjection b q) : q = p := by
  have h₁ := hproj q hq.1 hq.2.1
  have h₂ := hq.2.2 p hp hp₀
  have hz : (∑ i, (q i - p i) ^ 2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (q i - p i))).mp hz
  exact funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))

/-- Lemma 4.1, including uniqueness, arbitrary rank, repeated sites, and
zero sites. The compact parameter is defined by Euclidean projection. -/
theorem compactParameter_iff_signedContent {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (c : Fin n → ℝ) : IsCompactParameter μ c ↔ c = signedContent μ := by
  cases n with
  | zero =>
    constructor
    · intro _; exact funext fun i ↦ Fin.elim0 i
    · intro _
      refine ⟨Equiv.refl _, ?_, (fun _ ↦ 0), ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · refine ⟨?_, ?_, ?_⟩
        · intro i; exact Fin.elim0 i
        · intro i; exact Fin.elim0 i
        · intro x _ _; simp
      · intro i; exact Fin.elim0 i
  | succ n =>
    have hsite (i : Fin (n + 1)) : site μ i = μ i + (n : ℤ) - 2 * i.val := by
      simp only [site, Nat.cast_add, Nat.cast_one]; ring
    have hproj (e : Equiv.Perm (Fin (n + 1)))
        (he : Antitone (fun i ↦ (site μ (e i)).natAbs)) :
        let b := fun i ↦ (site μ (e i)).natAbs
        let p := fun i ↦ splitSymplecticContent (absoluteSites μ) (b i)
        Antitone p ∧ (∀ i, 0 ≤ p i) ∧
          ∀ x : Fin (n + 1) → ℝ, Antitone x → (∀ i, 0 ≤ x i) →
            (∑ i, (p i - ((b i : ℝ) - ((n + 1 : ℕ) : ℝ) + i.val)) ^ 2) +
                (∑ i, (x i - p i) ^ 2) ≤
              ∑ i, (x i - ((b i : ℝ) - ((n + 1 : ℕ) : ℝ) + i.val)) ^ 2 := by
      intro b p
      have hgap := splitSymplecticAbsoluteSites_two_step_spacing μ hμ e
        (by simpa only [hsite] using he)
      have hm : Finset.univ.val.map b = absoluteSites μ := by
        change Finset.univ.val.map ((fun i ↦ (site μ i).natAbs) ∘ e) = _
        rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
        rfl
      have heq : p = splitSymplecticSiteProjection b := by
        funext i
        rw [splitSymplecticSiteProjection_eq_content b he
          (by simpa only [b, hsite] using hgap), hm]
      rw [heq]
      simpa only [Nat.cast_add, Nat.cast_one] using
        splitSymplecticSiteProjection_spec b he (by simpa only [b, hsite] using hgap)
    constructor
    · rintro ⟨e, he, q, hq, hc⟩
      obtain ⟨hp, hp₀, hP⟩ := hproj e he
      let b := fun i ↦ (site μ (e i)).natAbs
      let p := fun i ↦ splitSymplecticContent (absoluteSites μ) (b i)
      have hqp : q = p := projection_unique b p q hp hp₀ hP hq
      funext i
      simpa only [Equiv.apply_symm_apply, hqp, p, b, signedContent] using hc (e.symm i)
    · rintro rfl
      obtain ⟨e, he, _⟩ := splitSymplecticContent_projection μ hμ
      have he' : Antitone (fun i ↦ (site μ (e i)).natAbs) := by simpa only [hsite] using he
      obtain ⟨hp, hp₀, hP⟩ := hproj e he'
      refine ⟨e, he', _, ⟨hp, hp₀, ?_⟩, fun _ ↦ rfl⟩
      intro x hx hx₀
      have h := hP x hx hx₀
      have hn : 0 ≤ ∑ i, (x i - splitSymplecticContent (absoluteSites μ)
          (site μ (e i)).natAbs) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      dsimp only at h
      linarith

/-- Existence and uniqueness of the signed compact parameter. -/
theorem existsUnique_compactParameter {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃! c, IsCompactParameter μ c := by
  refine ⟨signedContent μ, (compactParameter_iff_signedContent μ hμ _).mpr rfl, ?_⟩
  intro c hc
  exact (compactParameter_iff_signedContent μ hμ c).mp hc

end ClassicalFPP.SectionFour
