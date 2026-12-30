import Upq.Aq.Degrees
import Upq.Aq.Extension

/-! # Dimension of the positive compact root space -/

namespace Upq.Aq.Relative

def one (p m : ℕ) := m*p + p*m
def two (m : ℕ) := m*m
def middle (p m : ℕ) := one p m + two m

theorem upper_degree {p q m : ℕ} (e : ℤ) (hn : 0 < p+q) (hm : 0 < m+0) :
    degree (frame p q m 0 e hn hm) = middle p m := by
  simp only [frame,degree,upper_cons,lower_cons,upper_nil,lower_nil,middle,one,two]
  ring

end Upq.Aq.Relative
