import MatchDigits
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

def parityBit : ℕ → Bits → Bool
  | 0,_ => false
  | n+1,x => (x 0 ^^ parityBit n (shift x))

theorem parityBit_measurable (n) : Measurable (parityBit n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp
      ((measurable_pi_apply 0).prodMk (ih.comp shift_mp.measurable))

def code (a : Branch) (w : Stem) (j : ℕ) (x : Bits) : Label :=
  if w = pref a w.length then
    if j < a w.length then .wait (parityBit (a w.length - j) x)
    else if j = a w.length then .stop else .off
  else .off

theorem code_measurable (a w j) : Measurable (code a w j) := by
  unfold code
  split_ifs with h h'
  · exact Measurable.of_discrete.comp (parityBit_measurable _)
  all_goals exact measurable_const

theorem code_active (a w j x) :
    Active (code a w j x) ↔ w = pref a w.length ∧ j ≤ a w.length := by
  unfold code Active
  generalize pref a w.length = v
  split_ifs <;> simp_all <;> omega

theorem code_waits (a w j x) :
    Waits (code a w j x) ↔ w = pref a w.length ∧ j < a w.length := by
  unfold code Waits
  generalize pref a w.length = v
  split_ifs <;> simp_all

theorem code_stops (a w j x) :
    code a w j x = .stop ↔ w = pref a w.length ∧ j = a w.length := by
  unfold code
  generalize pref a w.length = v
  split_ifs <;> simp_all
  omega

theorem code_flag (a w j x) (hw : w = pref a w.length) :
    flag (code a w j x) = parityBit (a w.length - j) x := by
  unfold code
  rw [if_pos hw]
  split_ifs with hj <;> first | rfl | rw [Nat.sub_eq_zero_of_le (le_of_not_gt hj)]; rfl

theorem code_parity (a w j x) :
    flag (code a w (j+1) (shift x)) = demand (code a w j x) (x 0) := by
  by_cases hw : w = pref a w.length
  · rw [code_flag _ _ _ _ hw]
    by_cases he : j < a w.length
    · have he' : a w.length - j = (a w.length - (j+1)) + 1 := by omega
      rw [code, if_pos hw,if_pos he,demand,he',parityBit]
      simp
    · rw [Nat.sub_eq_zero_of_le (by omega),code, if_pos hw,if_neg he]
      split <;> rfl
  · simp [code,hw,flag,demand,parityBit]

theorem rules_code {T a} (ha : BranchOf T a) : Rules T (code a) where
  measurable := code_measurable a
  root := Eventually.of_forall fun _ => (code_active _ _ _ _).mpr ⟨rfl, Nat.zero_le _⟩
  allowed := by
    intro w j
    refine Eventually.of_forall fun x hx => ?_
    have he := (pref_append a w j).mpr ((code_stops _ _ _ _).mp hx)
    exact he.symm ▸ (show pref a (w ++ [j]).length ∈ T by
      rw [List.length_append,List.length_singleton]
      exact ha _)
  zero := by
    intro w j
    exact Eventually.of_forall fun z => by
      simp only [code_waits,code_active]
      rfl
  one := by
    intro w j
    exact Eventually.of_forall fun z => by simp only
      [code_stops,code_active,pref_append,Nat.zero_le,and_true]
  parity := fun _ _ => Eventually.of_forall fun _ => code_parity _ _ _ _

theorem solve_iff (T : Tree) : (∃ m, Rules T m) ↔ ∃ a, BranchOf T a :=
  ⟨fun ⟨m,h⟩ => ⟨read m,h.branch⟩,fun ⟨a,h⟩ => ⟨code a,rules_code h⟩⟩

end Matching

#print axioms Matching.parityBit_measurable
#print axioms Matching.code_measurable
#print axioms Matching.code_active
#print axioms Matching.code_waits
#print axioms Matching.code_stops
#print axioms Matching.code_flag
#print axioms Matching.code_parity
#print axioms Matching.rules_code
#print axioms Matching.solve_iff
