import Upq.RightNegative

/-! # Sign comparison for a commuting Hermitian family -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing

theorem sign (h : Crossing A B M) (ht : t ∈ Ioc (0:ℝ) 1)
    (hv : UnitLine (A t) (B t) v) (ha : square (A t) v ≤ 0) :
    0 ≤ square (B t) v := by
  by_contra! hb
  obtain ⟨s,hs,_⟩ := h.earlier ht hv ha hb
  have hn : (negative A B).Nonempty := ⟨s,hs⟩
  let u := sInf (negative A B)
  have hl : 0 ≤ u := le_csInf hn (fun _ hx ↦ hx.1.1.le)
  have hbdd : BddBelow (negative A B) := ⟨0,fun _ hx ↦ hx.1.1.le⟩
  have hu : u < 1 := lt_of_le_of_lt (csInf_le hbdd hs) hs.1.2
  obtain ⟨x,hx,ha',hb'⟩ := h.inf_line hn
  have hp : 0 < u := by
    refine lt_of_le_of_ne hl ?_
    intro he
    change 0 = sInf (negative A B) at he
    rw [← he] at hx ha' hb'
    exact (h.start x hx ha').not_ge hb'
  have hq : square (B u) x < 0 := by
    refine lt_of_le_of_ne hb' ?_
    intro hz
    have he : B u x = 0 := by rw [hx.2.2,hz,Complex.ofReal_zero,zero_smul]
    have he' : A u x = 0 := h.kernel u ⟨hp,hu⟩ (mem_ker.mpr he)
    change square (A u) x < 0 at ha'
    simp [square,pairRe,he'] at ha'
  obtain ⟨r,hr,hr'⟩ := h.earlier ⟨hp,hu.le⟩ hx ha'.le hq
  exact hr'.not_ge (csInf_le hbdd hr)

end Crossing
end Upq.Hermitian
