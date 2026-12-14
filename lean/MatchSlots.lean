import MatchConvergence
import MatchCycle
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-!
A test contributes two incoming arrows. They occupy different
slots exactly when their two predicates agree. On either slot the
cycle calculation takes place pointwise. The measure-preserving
coordinate identifications of these slots are made in the paper.
-/

def firstSlot (z : Label) : Bool := match z with
  | .wait _ => true
  | _ => false

def activeSlot (z : Label) : Bool := decide (z ≠ .off)
def lastSlot (z : Label) : Bool := decide (z = .stop)

theorem firstSlot_yes (z) : firstSlot z ↔ Waits z := by
  cases z <;> simp [firstSlot,Waits]

theorem activeSlot_yes (z) : activeSlot z ↔ Active z := by
  simp [activeSlot,Active]

theorem lastSlot_yes (z) : lastSlot z ↔ z = .stop := by
  simp [lastSlot]

def load (u v s : Bool) := (if u = s then 1 else 0) + (if (!v) = s then 1 else 0)

def PairCover (u v : Bool) : Prop := ∀ s, load u v s = 1

theorem pair_cover (u v) : PairCover u v ↔ u = v := by
  cases u <;> cases v <;> simp [PairCover,load,Bool.forall_bool]

theorem ports_to_slot (k : ℕ) (p : ℕ → ℕ) :
    (∃ e, Cycle k p e) ↔ OnePort k p := by
  constructor
  · rintro ⟨e,he⟩
    exact he.required
  · intro h
    exact ((odd_cycle k p).mpr h).exists

structure Covered (T : Tree) (m : Rows) : Prop where
  measurable : ∀ w j, Measurable (m w j)
  root : ∀ᵐ x ∂coins, Active (m [] 0 x)
  allowed : ∀ w j, ∀ᵐ x ∂coins, m w j x = .stop → w ++ [j] ∈ T
  zero : ∀ w j, ∀ᵐ z ∂coins.prod coins,
    PairCover (firstSlot (m w j z.1)) (activeSlot (m w (j+1) z.2))
  one : ∀ w j, ∀ᵐ z ∂coins.prod coins,
    PairCover (lastSlot (m w j z.1)) (activeSlot (m (w ++ [j]) 0 z.2))
  parity : ∀ w j, ∀ᵐ x ∂coins,
    PairCover (demand (m w j x) (x 0)) (flag (m w (j+1) (shift x)))

theorem covered_iff (T m) : Covered T m ↔ Rules T m := by
  constructor
  · intro h
    refine ⟨h.measurable,h.root,h.allowed,?_,?_,?_⟩
    · intro w j
      filter_upwards [h.zero w j] with z hz
      exact (firstSlot_yes _).symm.trans ((Bool.eq_iff_iff.mp ((pair_cover _ _).mp hz)).trans
        (activeSlot_yes _))
    · intro w j
      filter_upwards [h.one w j] with z hz
      exact (lastSlot_yes _).symm.trans ((Bool.eq_iff_iff.mp ((pair_cover _ _).mp hz)).trans
        (activeSlot_yes _))
    · intro w j
      filter_upwards [h.parity w j] with x hx using ((pair_cover _ _).mp hx).symm
  · intro h
    refine ⟨h.measurable,h.root,h.allowed,?_,?_,?_⟩
    · intro w j
      filter_upwards [h.zero w j] with z hz
      exact (pair_cover _ _).mpr (Bool.eq_iff_iff.mpr
        ((firstSlot_yes _).trans (hz.trans (activeSlot_yes _).symm)))
    · intro w j
      filter_upwards [h.one w j] with z hz
      exact (pair_cover _ _).mpr (Bool.eq_iff_iff.mpr
        ((lastSlot_yes _).trans (hz.trans (activeSlot_yes _).symm)))
    · intro w j
      filter_upwards [h.parity w j] with x hx using (pair_cover _ _).mpr hx.symm

theorem complete_analytic_cover :
    AnalyticSet {s : Switches | ∃ m, Covered (enabled s) m} ∧
    ∀ A : Set Branch, AnalyticSet A →
      ∃ s : Branch → Switches, Continuous s ∧ (∀ x, Rooted (s x)) ∧
        ∀ x, x ∈ A ↔ ∃ m, Covered (enabled (s x)) m := by
  simp only [covered_iff]
  exact complete_analytic_rules

/-- When the private vertex g0 has edges to two outside positions,
their combined use is x. Internal edges are 01, 12, 13 and 23. -/
theorem guard (x a b c d : ℕ) :
    (x + a = 1 ∧ a + b + c = 1 ∧ b + d = 1 ∧ c + d = 1) ↔
    (x = 0 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  omega

end Matching

#print axioms Matching.firstSlot_yes
#print axioms Matching.activeSlot_yes
#print axioms Matching.lastSlot_yes
#print axioms Matching.pair_cover
#print axioms Matching.ports_to_slot
#print axioms Matching.covered_iff
#print axioms Matching.complete_analytic_cover
#print axioms Matching.guard
