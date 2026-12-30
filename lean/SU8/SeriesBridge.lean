import SU8.SeriesBranches
import SU8.ReducedSelection

/-! The series hypotheses give the local facts required by the rational projection. -/
noncomputable section
namespace SU8.ReducedTransfer
open SU8.BranchOrders SU8.BranchSeries SU8.IntegralTransfer SU8.PaperCertificate
def Source.branches (s : Source) :=
  ∃ a b : Polynomial ℂ, a*b = extC ((s.a*s.b).map rat) ∧
    Models (extC (s.p.map rat)) a b (extC (s.q.map rat)) (extC (s.e.map rat))

theorem Agrees.orders {s : Source} (h : Agrees s) (m : s.branches) : s.orders := by
  have np := (Algorithm.nonzero checked_factors).1
  have hp := (profile h.p h.dp checked_factors.degP np).2.2
  obtain ⟨a,b,h,m⟩ := m
  exact ⟨a,b,h,Models.orders m (Polynomial.map_ne_zero hp)⟩

end SU8.ReducedTransfer
